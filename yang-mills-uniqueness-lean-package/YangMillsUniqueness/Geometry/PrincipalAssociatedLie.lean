import YangMillsUniqueness.Geometry.PrincipalCocycleBundle
import YangMillsUniqueness.Geometry.CocycleAdjointBundles
import YangMillsUniqueness.Geometry.GroupAdjointEquivalence

/-! The constructed Lie bundle is the actual associated adjoint bundle
at the level of the orbit quotient. The orbit relation is explicit;
the resulting bijection is proved, not built into the relation. -/

namespace YangMillsUniqueness.Geometry.PrincipalAssociatedLie
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Principal := PrincipalCocycleBundle.Total G c
abbrev Associated := (CocycleAdjointBundles.lieCore G c).TotalSpace

def associate (p : Principal G c) (X : G.lie) : Associated G c :=
  ⟨p.proj,GroupAdjointEquivalence.action G (show G.Point from p.snd) X⟩

theorem coordinates (i : ι) (p : Principal G c) (X : G.lie) :
    ((CocycleAdjointBundles.lieCore G c).localTriv i (associate G c p X)).2 =
      GroupAdjointEquivalence.action G (((PrincipalCocycleBundle.core G c).localTriv i p).2) X := by
  change GroupAdjointEquivalence.action G (c.transition (c.indexAt p.proj) i p.proj)
    (GroupAdjointEquivalence.action G (show G.Point from p.snd) X) =
      GroupAdjointEquivalence.action G (c.transition (c.indexAt p.proj) i p.proj*(show G.Point from p.snd)) X
  exact congrArg (fun T : G.lie →L[ℝ] G.lie => T X)
    (GroupAdjointEquivalence.action_mul G (c.transition (c.indexAt p.proj) i p.proj) (show G.Point from p.snd)).symm

theorem equivariant (p : Principal G c) (q : G.Point) (X : G.lie) :
    associate G c (PrincipalCocycleBundle.act G c p q) X =
      associate G c p (GroupAdjointEquivalence.action G q X) := by
  apply congrArg (fun Y : G.lie => (⟨p.proj,Y⟩ : Associated G c))
  exact congrArg (fun T : G.lie →L[ℝ] G.lie => T X)
    (GroupAdjointEquivalence.action_mul G (show G.Point from p.snd) q)

theorem surjective : Function.Surjective (fun z : Principal G c × G.lie => associate G c z.1 z.2) := by
  intro b
  refine ⟨(⟨b.proj,(1 : G.Point)⟩,(show G.lie from b.snd)),?_⟩
  change (⟨b.proj,GroupAdjointEquivalence.action G 1 (show G.lie from b.snd)⟩ : Associated G c) = b
  rw [GroupAdjointEquivalence.action_one,ContinuousLinearMap.id_apply]

def Related (s t : Principal G c × G.lie) : Prop :=
  ∃ q : G.Point, PrincipalCocycleBundle.act G c s.1 q = t.1 ∧ s.2 = GroupAdjointEquivalence.action G q t.2

theorem related_iff (s t : Principal G c × G.lie) : Related G c s t ↔
    associate G c s.1 s.2 = associate G c t.1 t.2 := by
  constructor
  · rintro ⟨q,hp,hX⟩
    rw [hX,← equivariant G c,hp]
  · intro h
    rcases s with ⟨⟨x,u⟩,X⟩
    rcases t with ⟨⟨y,v⟩,Y⟩
    have hb : x = y := congrArg TotalSpace.proj h
    subst y
    have hX : GroupAdjointEquivalence.action G (show G.Point from u) X =
        GroupAdjointEquivalence.action G (show G.Point from v) Y :=
      congrArg (fun b : Associated G c => (show G.lie from b.snd)) h
    refine ⟨(show G.Point from u)⁻¹*(show G.Point from v),?_,?_⟩
    · change (⟨x,(show G.Point from u)*((show G.Point from u)⁻¹*(show G.Point from v))⟩ : Principal G c) = ⟨x,v⟩
      rw [← mul_assoc,mul_inv_cancel,one_mul]
    · have he := congrArg (GroupAdjointEquivalence.action G (show G.Point from u)⁻¹) hX
      rw [GroupAdjointEquivalence.inverse_left] at he
      exact he.trans (congrArg (fun T : G.lie →L[ℝ] G.lie => T Y)
        (GroupAdjointEquivalence.action_mul G (show G.Point from u)⁻¹ (show G.Point from v)).symm)

def setoid : Setoid (Principal G c × G.lie) where
  r := Related G c
  iseqv := ⟨fun s => (related_iff G c s s).mpr rfl,
    fun h => (related_iff G c _ _).mpr ((related_iff G c _ _).mp h).symm,
    fun h k => (related_iff G c _ _).mpr (((related_iff G c _ _).mp h).trans ((related_iff G c _ _).mp k))⟩

def quotientMap : Quotient (setoid G c) → Associated G c :=
  Quotient.lift (fun z => associate G c z.1 z.2) (fun s t h => (related_iff G c s t).mp h)

theorem quotient_injective : Function.Injective (quotientMap G c) := by
  intro s t
  refine Quotient.inductionOn₂ s t ?_
  intro s t h
  exact Quotient.sound ((related_iff G c s t).mpr h)

theorem quotient_surjective : Function.Surjective (quotientMap G c) := by
  intro b
  obtain ⟨s,hs⟩ := surjective G c b
  exact ⟨Quotient.mk _ s,hs⟩

def quotientEquiv : Quotient (setoid G c) ≃ Associated G c :=
  Equiv.ofBijective (quotientMap G c) ⟨quotient_injective G c,quotient_surjective G c⟩

theorem continuous_associate : Continuous (fun z : Principal G c × G.lie => associate G c z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · change ContinuousAt (fun a : Principal G c × G.lie => a.1.proj) z
    exact (PrincipalCocycleBundle.core G c).continuous_proj.continuousAt.comp continuousAt_fst
  · let i := c.indexAt z.1.proj
    have hs : z.1 ∈ ((PrincipalCocycleBundle.core G c).localTriv i).source := c.mem_baseSet_at z.1.proj
    have ht : ContinuousAt ((PrincipalCocycleBundle.core G c).localTriv i) z.1 :=
      ((PrincipalCocycleBundle.core G c).localTriv i).continuousOn.continuousAt
        (((PrincipalCocycleBundle.core G c).localTriv i).open_source.mem_nhds hs)
    have hA : Continuous (GroupAdjointEquivalence.action G) := (GroupAdjointOperator.lie_smooth G).continuous.comp G.continuous_mat
    have hc : ContinuousAt (fun a : Principal G c × G.lie =>
        GroupAdjointEquivalence.action G (((PrincipalCocycleBundle.core G c).localTriv i a.1).2) a.2) z :=
      (hA.continuousAt.comp (ht.comp continuousAt_fst).snd).clm_apply continuousAt_snd
    change ContinuousAt (fun a : Principal G c × G.lie => ((CocycleAdjointBundles.lieCore G c).localTriv i (associate G c a.1 a.2)).2) z
    simpa only [coordinates G c i] using hc

end
end YangMillsUniqueness.Geometry.PrincipalAssociatedLie
