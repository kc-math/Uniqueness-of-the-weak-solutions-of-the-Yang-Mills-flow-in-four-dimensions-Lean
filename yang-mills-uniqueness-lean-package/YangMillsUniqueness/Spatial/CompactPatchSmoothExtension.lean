import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Geometry.ClosedMatrixLie
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A fixed smooth cutoff extends locally smooth connection coefficients
from an open neighborhood of a compact chart window. It preserves the
connection and its curvature on the working open patch and preserves the
proper Lie algebra. The cutoff is constructed, not supplied. -/

namespace YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
noncomputable section
open MeasureTheory Geometry Set Filter Manifold
open WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {K V : Set Domain}

theorem exists_cutoff (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ᶠ x in 𝓝ˢ K, χ x=1) ∧
      (∀ x ∉ V, ∀ᶠ y in 𝓝 x, χ y=0) ∧ (∀ x, χ x ∈ Icc 0 1) := by
  obtain ⟨f,h0,h1,h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ,Domain))
    hV.isClosed_compl hK.isClosed (show Disjoint Vᶜ K from disjoint_left.mpr fun x hx h => hx (hKV h))
  exact ⟨f,f.contMDiff.contDiff,h1,fun x hx => h0.filter_mono (nhds_le_nhdsSet hx),h01⟩

def cutoff (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) : Domain → ℝ :=
  Classical.choose (exists_cutoff hK hV hKV)

theorem cutoff_smooth (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoff hK hV hKV) :=
  (Classical.choose_spec (exists_cutoff hK hV hKV)).1

theorem cutoff_one (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {x : Domain} (hx : x ∈ K) :
    cutoff hK hV hKV x=1 :=
  (Classical.choose_spec (exists_cutoff hK hV hKV)).2.1.self_of_nhdsSet x hx

theorem cutoff_zero_nhds (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {x : Domain} (hx : x ∉ V) :
    ∀ᶠ y in 𝓝 x, cutoff hK hV hKV y=0 :=
  (Classical.choose_spec (exists_cutoff hK hV hKV)).2.2.1 x hx

variable {rank : ℕ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)

def extend (B : MatrixConnection rank) : MatrixConnection rank :=
  fun x i => cutoff hK hV hKV x • B x i

theorem extend_eq (B : MatrixConnection rank) {x : Domain} (hx : x ∈ K) (i : Fin 4) :
    extend hK hV hKV B x i=B x i := by
  rw [extend,cutoff_one hK hV hKV hx,one_smul]

theorem extend_smooth (B : MatrixConnection rank)
    (hB : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x i) V) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => extend hK hV hKV B x i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ V
  · exact (cutoff_smooth hK hV hKV).contDiffAt.smul ((hB i).contDiffAt (hV.mem_nhds hx))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [cutoff_zero_nhds hK hV hKV hx] with y hy
    rw [extend,hy,zero_smul]

theorem extend_lie (G : ClosedMatrixGroup rank) (B : MatrixConnection rank)
    (hLie : ∀ x ∈ V, ∀ i, B x i ∈ G.lie) (x : Domain) (i : Fin 4) :
    extend hK hV hKV B x i ∈ G.lie := by
  by_cases hx : x ∈ V
  · exact G.lie.smul_mem _ (hLie x hx i)
  · have hz := (cutoff_zero_nhds hK hV hKV hx).self_of_nhds
    rw [extend,hz,zero_smul]
    exact G.lie.zero_mem

theorem curvature_eq_on {U : Set Domain} (hU : IsOpen U) (hUK : U ⊆ K)
    (B : MatrixConnection rank) {x : Domain} (hx : x ∈ U) (i j : Fin 4) :
    CoordinateCurvature.curvature (extend hK hV hKV B) x i j=CoordinateCurvature.curvature B x i j := by
  have hd (k : Fin 4) : fderiv ℝ (fun y => extend hK hV hKV B y k) x=fderiv ℝ (fun y => B y k) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact extend_eq hK hV hKV B (hUK hy) k
  simp only [CoordinateCurvature.curvature,CoordinateCurvature.derivativeArray]
  rw [hd j,hd i,extend_eq hK hV hKV B (hUK hx) i,extend_eq hK hV hKV B (hUK hx) j]

end
end YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
