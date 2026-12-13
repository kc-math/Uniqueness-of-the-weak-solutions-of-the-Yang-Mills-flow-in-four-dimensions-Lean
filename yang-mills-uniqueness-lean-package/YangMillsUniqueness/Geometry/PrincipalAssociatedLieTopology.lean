import YangMillsUniqueness.Geometry.PrincipalAssociatedLie
import Mathlib.Topology.Constructions

/-! The genuine associated orbit quotient has exactly the topology of
the constructed smooth Lie bundle. Continuous local representatives
prove continuity of the inverse quotient identification. -/

namespace YangMillsUniqueness.Geometry.PrincipalAssociatedLieTopology
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric PrincipalAssociatedLie
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def localRepresentative (i : ι) (b : Associated G c) : Principal G c × G.lie :=
  (((PrincipalCocycleBundle.core G c).localTriv i).toOpenPartialHomeomorph.symm (b.proj,(1 : G.Point)),
    ((CocycleAdjointBundles.lieCore G c).localTriv i b).2)

theorem representative_inverse (i : ι) {b : Associated G c}
    (hb : b ∈ ((CocycleAdjointBundles.lieCore G c).localTriv i).source) :
    associate G c (localRepresentative G c i b).1 (localRepresentative G c i b).2 = b := by
  let e := (CocycleAdjointBundles.lieCore G c).localTriv i
  let p := (PrincipalCocycleBundle.core G c).localTriv i
  have hx : b.proj ∈ c.baseSet i := hb
  have ht : (b.proj,(1 : G.Point)) ∈ p.target := ⟨hx,mem_univ _⟩
  apply e.toOpenPartialHomeomorph.injOn (show associate G c (localRepresentative G c i b).1 (localRepresentative G c i b).2 ∈ e.source from hx) hb
  apply Prod.ext
  · rfl
  · change ((CocycleAdjointBundles.lieCore G c).localTriv i (associate G c _ _)).2 = _
    rw [PrincipalAssociatedLie.coordinates G c i]
    have he : (p (p.toOpenPartialHomeomorph.symm (b.proj,(1 : G.Point)))).2 = 1 :=
      congrArg Prod.snd (p.toOpenPartialHomeomorph.right_inv ht)
    change GroupAdjointEquivalence.action G (p (p.toOpenPartialHomeomorph.symm (b.proj,(1 : G.Point)))).2 (e b).2 = (e b).2
    rw [he,GroupAdjointEquivalence.action_one,ContinuousLinearMap.id_apply]

theorem continuousOn_representative (i : ι) : ContinuousOn (localRepresentative G c i)
    ((CocycleAdjointBundles.lieCore G c).localTriv i).source := by
  let e := (CocycleAdjointBundles.lieCore G c).localTriv i
  let p := (PrincipalCocycleBundle.core G c).localTriv i
  have hp : ContinuousOn (fun b : Associated G c => p.toOpenPartialHomeomorph.symm (b.proj,(1 : G.Point))) e.source :=
    p.toOpenPartialHomeomorph.continuousOn_symm.comp
      ((CocycleAdjointBundles.lieCore G c).continuous_proj.prodMk continuous_const).continuousOn
      (fun b hb => ⟨hb,mem_univ _⟩)
  exact hp.prodMk e.continuousOn.snd

theorem continuous_quotientMap : Continuous (quotientMap G c) :=
  (continuous_associate G c).quotient_lift (fun s t h => (related_iff G c s t).mp h)

theorem continuous_inverse : Continuous (quotientEquiv G c).symm := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let i := c.indexAt b.proj
  let e := (CocycleAdjointBundles.lieCore G c).localTriv i
  have hb : b ∈ e.source := c.mem_baseSet_at b.proj
  have hm : Continuous (fun s : Principal G c × G.lie => Quotient.mk (setoid G c) s) := continuous_quotient_mk'
  have hc := hm.continuousAt.comp ((continuousOn_representative G c i).continuousAt (e.open_source.mem_nhds hb))
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hb] with a ha
  apply (quotientEquiv G c).injective
  rw [Equiv.apply_symm_apply]
  exact (representative_inverse G c i ha).symm

def quotientHomeomorph : Quotient (setoid G c) ≃ₜ Associated G c :=
  { quotientEquiv G c with
    continuous_toFun := continuous_quotientMap G c
    continuous_invFun := continuous_inverse G c }

end
end YangMillsUniqueness.Geometry.PrincipalAssociatedLieTopology
