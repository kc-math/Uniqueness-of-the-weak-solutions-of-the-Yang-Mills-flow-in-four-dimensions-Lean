import YangMillsUniqueness.Geometry.SmoothPrincipalCocycle
import Mathlib.Topology.FiberBundle.Basic

/-! The actual locally trivial principal total space of a smooth group
cocycle, with literal right group action, free and transitive fibers.
This constructs the topology; a Lie-group manifold on G is not assumed. -/

namespace YangMillsUniqueness.Geometry.PrincipalCocycleBundle
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def core : FiberBundleCore ι M G.Point where
  baseSet := c.baseSet
  isOpen_baseSet := c.open_baseSet
  indexAt := c.indexAt
  mem_baseSet_at := c.mem_baseSet_at
  coordChange i j x q := c.transition i j x * q
  coordChange_self i x hx q := by rw [SmoothPrincipalCocycle.transition_self G c i hx,one_mul]
  continuousOn_coordChange i j := by
    have ht : ContinuousOn (fun p : M × G.Point => c.transition i j p.1)
        ((c.baseSet i ∩ c.baseSet j) ×ˢ univ) :=
      (SmoothPrincipalCocycle.continuous_transition G c i j).comp continuousOn_fst (fun _ hp => hp.1)
    exact ht.mul continuousOn_snd
  coordChange_comp i j k x hx q := by
    rw [← mul_assoc,← c.cocycle i j k x hx.1.1 hx.1.2 hx.2]

abbrev Total := (core G c).TotalSpace

def act (z : Total G c) (q : G.Point) : Total G c := ⟨z.1,(show G.Point from z.2)*q⟩

theorem act_one (z : Total G c) : act G c z 1 = z := by
  cases z
  simp only [act,mul_one]

theorem act_mul (z : Total G c) (q r : G.Point) : act G c (act G c z q) r = act G c z (q*r) := by
  cases z
  exact congrArg (fun v : G.Point => (⟨_,v⟩ : Total G c)) (mul_assoc _ _ _)

theorem local_action (i : ι) (z : Total G c) (q : G.Point) :
    ((core G c).localTriv i (act G c z q)).2 = ((core G c).localTriv i z).2*q := by
  change c.transition (c.indexAt z.1) i z.1*((show G.Point from z.2)*q) =
    (c.transition (c.indexAt z.1) i z.1*(show G.Point from z.2))*q
  exact (mul_assoc _ _ _).symm

theorem continuous_act : Continuous (fun z : Total G c × G.Point => act G c z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · change ContinuousAt (fun a : Total G c × G.Point => a.1.proj) z
    exact (core G c).continuous_proj.continuousAt.comp continuousAt_fst
  ·
    let i := c.indexAt z.1.proj
    have hs : z.1 ∈ ((core G c).localTriv i).source := c.mem_baseSet_at z.1.proj
    have ht : ContinuousAt ((core G c).localTriv i) z.1 :=
      ((core G c).localTriv i).continuousOn.continuousAt (((core G c).localTriv i).open_source.mem_nhds hs)
    have hc : ContinuousAt (fun a : Total G c × G.Point => ((core G c).localTriv i a.1).2*a.2) z :=
      (ht.comp continuousAt_fst).snd.mul continuousAt_snd
    change ContinuousAt (fun a : Total G c × G.Point => ((core G c).localTriv i (act G c a.1 a.2)).2) z
    simpa only [local_action G c i] using hc

theorem free (z : Total G c) {q r : G.Point} (h : act G c z q = act G c z r) : q = r := by
  have he : (show G.Point from z.2)*q = (show G.Point from z.2)*r := congrArg TotalSpace.snd h
  exact mul_left_cancel he

theorem transitive (x : M) (u v : (core G c).Fiber x) :
    ∃ q : G.Point, act G c (⟨x,u⟩ : Total G c) q = ⟨x,v⟩ := by
  refine ⟨(show G.Point from u)⁻¹*(show G.Point from v),?_⟩
  change (⟨x,(show G.Point from u)*((show G.Point from u)⁻¹*(show G.Point from v))⟩ : Total G c) = _
  rw [← mul_assoc,mul_inv_cancel,one_mul]

end
end YangMillsUniqueness.Geometry.PrincipalCocycleBundle
