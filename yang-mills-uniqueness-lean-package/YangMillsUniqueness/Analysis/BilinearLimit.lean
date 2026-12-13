import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Joint strong limits under an actual continuous bilinear map. -/

namespace YangMillsUniqueness.BilinearLimit
open Filter
open scoped Topology

theorem tendsto {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {l : Filter ι} {u : ι → X} {v : ι → Y} {x : X} {y : Y}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun n => B (u n) (v n)) l (𝓝 (B x y)) :=
  (B.continuous₂.tendsto (x, y)).comp (hu.prodMk_nhds hv)

end YangMillsUniqueness.BilinearLimit
