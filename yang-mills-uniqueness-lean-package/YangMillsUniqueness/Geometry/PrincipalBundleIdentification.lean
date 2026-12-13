import YangMillsUniqueness.Geometry.PrincipalBundleAtlas

/-! The cocycle model reconstructed from actual equivariant frames is
equivariantly homeomorphic to the original principal total space. The
maps preserve the projection and agree with every valid local frame. -/

namespace YangMillsUniqueness.Geometry.PrincipalBundleIdentification
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open PrincipalBundleAtlas
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank) (proj : Z → M)
  (d : PrincipalBundleAtlas.Data (ι := ι) G proj)

abbrev Model := PrincipalCocycleBundle.Total G (cocycle G proj d)

def toOriginal (z : Model G proj d) : Z :=
  (d.frame (d.indexAt z.proj)).toOpenPartialHomeomorph.symm (z.proj,(show G.Point from z.snd))

def toModel (z : Z) : Model G proj d := ⟨proj z,(d.frame (d.indexAt (proj z)) z).2⟩

theorem toOriginal_proj (z : Model G proj d) : proj (toOriginal G proj d z) = z.proj :=
  (d.frame (d.indexAt z.proj)).proj_symm_apply' (d.covers z.proj)

theorem toOriginal_toModel (z : Z) : toOriginal G proj d (toModel G proj d z) = z :=
  (d.frame (d.indexAt (proj z))).symm_apply_mk_proj
    ((d.frame (d.indexAt (proj z))).mem_source.mpr (d.covers (proj z)))

theorem toModel_toOriginal (z : Model G proj d) : toModel G proj d (toOriginal G proj d z) = z := by
  rcases z with ⟨x,q⟩
  have hp := toOriginal_proj G proj d (⟨x,q⟩ : Model G proj d)
  have ht : (x,(show G.Point from q)) ∈ (d.frame (d.indexAt x)).target :=
    (d.frame (d.indexAt x)).mem_target.mpr (d.covers x)
  have he := (d.frame (d.indexAt x)).toOpenPartialHomeomorph.right_inv ht
  change (⟨proj (toOriginal G proj d ⟨x,q⟩),
    (d.frame (d.indexAt (proj (toOriginal G proj d ⟨x,q⟩))) (toOriginal G proj d ⟨x,q⟩)).2⟩ : Model G proj d) = ⟨x,q⟩
  rw [hp]
  exact congrArg (fun v : G.Point => (⟨x,v⟩ : Model G proj d)) (congrArg Prod.snd he)

theorem model_coordinates (i : ι) (z : Z) (hz : proj z ∈ (d.frame i).baseSet) :
    ((PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv i (toModel G proj d z)).2 = (d.frame i z).2 :=
  (change_coordinates G proj d (d.indexAt (proj z)) i z (d.covers (proj z)) hz).symm

theorem original_coordinates (i : ι) (z : Model G proj d) (hz : z.proj ∈ (d.frame i).baseSet) :
    (d.frame i (toOriginal G proj d z)).2 =
      ((PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv i z).2 := by
  have he := model_coordinates G proj d i (toOriginal G proj d z) (by rw [toOriginal_proj G proj d]; exact hz)
  rw [toModel_toOriginal] at he
  exact he.symm

theorem continuous_toModel : Continuous (toModel G proj d) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · exact (PrincipalBundleAtlas.continuous_proj G proj d).continuousAt
  · let i := d.indexAt (proj z)
    change ContinuousAt (fun a : Z =>
      ((PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv i (toModel G proj d a)).2) z
    have hz : z ∈ (d.frame i).source := (d.frame i).mem_source.mpr (d.covers (proj z))
    have hc : ContinuousAt (fun a : Z => (d.frame i a).2) z :=
      ((d.frame i).toOpenPartialHomeomorph.continuousOn.continuousAt ((d.frame i).open_source.mem_nhds hz)).snd
    apply hc.congr_of_eventuallyEq
    filter_upwards [(d.frame i).open_source.mem_nhds hz] with a ha
    exact model_coordinates G proj d i a ((d.frame i).mem_source.mp ha)

theorem continuous_toOriginal : Continuous (toOriginal G proj d) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := d.indexAt z.proj
  let e := (PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv i
  have hz : z ∈ e.source := d.covers z.proj
  have hlocal : ContinuousAt (fun a : Model G proj d => (a.proj,(e a).2)) z :=
    (PrincipalCocycleBundle.core G (cocycle G proj d)).continuous_proj.continuousAt.prodMk
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hz)).snd)
  have ht : (z.proj,(e z).2) ∈ (d.frame i).target :=
    (d.frame i).mem_target.mpr (d.covers z.proj)
  have hi := (d.frame i).toOpenPartialHomeomorph.continuousOn_symm.continuousAt
    ((d.frame i).open_target.mem_nhds ht)
  have hc := hi.comp (f := fun a : Model G proj d => (a.proj,(e a).2)) hlocal
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with a ha
  have hpa : proj (toOriginal G proj d a) ∈ (d.frame i).baseSet := by rw [toOriginal_proj G proj d]; exact ha
  have hinv := (d.frame i).symm_apply_mk_proj ((d.frame i).mem_source.mpr hpa)
  rw [toOriginal_proj G proj d,original_coordinates G proj d i a ha] at hinv
  exact hinv.symm

def homeomorph : Model G proj d ≃ₜ Z where
  toFun := toOriginal G proj d
  invFun := toModel G proj d
  left_inv := toModel_toOriginal G proj d
  right_inv := toOriginal_toModel G proj d
  continuous_toFun := continuous_toOriginal G proj d
  continuous_invFun := continuous_toModel G proj d

theorem equivariant (z : Model G proj d) (q : G.Point) :
    homeomorph G proj d (PrincipalCocycleBundle.act G (cocycle G proj d) z q) =
      d.right (homeomorph G proj d z) q := by
  apply (homeomorph G proj d).symm.injective
  change toModel G proj d (toOriginal G proj d _) = toModel G proj d (d.right (toOriginal G proj d z) q)
  rw [toModel_toOriginal]
  apply (PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv (d.indexAt z.proj) |>.toOpenPartialHomeomorph.injOn
    (show PrincipalCocycleBundle.act G (cocycle G proj d) z q ∈ _ from d.covers z.proj)
    (show toModel G proj d (d.right (toOriginal G proj d z) q) ∈ _ from by
      change proj (d.right (toOriginal G proj d z) q) ∈ (d.frame (d.indexAt z.proj)).baseSet
      rw [d.right_proj,toOriginal_proj G proj d]; exact d.covers z.proj)
  apply Prod.ext
  · change z.proj = proj (d.right (toOriginal G proj d z) q)
    rw [d.right_proj,toOriginal_proj G proj d]
  · change ((PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv (d.indexAt z.proj)
      (PrincipalCocycleBundle.act G (cocycle G proj d) z q)).2 =
      ((PrincipalCocycleBundle.core G (cocycle G proj d)).localTriv (d.indexAt z.proj)
        (toModel G proj d (d.right (toOriginal G proj d z) q))).2
    rw [PrincipalCocycleBundle.local_action,model_coordinates G proj d _ _ (by
      rw [d.right_proj,toOriginal_proj G proj d]; exact d.covers z.proj),
      d.equivariant _ _ (by rw [toOriginal_proj G proj d]; exact d.covers z.proj),
      original_coordinates G proj d _ z (d.covers z.proj)]

end
end YangMillsUniqueness.Geometry.PrincipalBundleIdentification
