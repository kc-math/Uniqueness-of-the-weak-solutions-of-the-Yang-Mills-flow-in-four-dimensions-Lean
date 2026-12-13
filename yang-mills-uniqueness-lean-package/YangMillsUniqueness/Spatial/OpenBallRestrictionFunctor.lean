import YangMillsUniqueness.Spatial.OpenBallRestriction

/-! Actual nested restriction composes on Lp classes. Consequently
shrinking an interior ball decreases its restricted norm. -/

namespace YangMillsUniqueness.Spatial.OpenBallRestrictionFunctor
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set Domain} {c b : Domain} {r s : ℝ}
  (hBU : ball b s⊆U) (hCB : ball c r⊆ball b s)

theorem comp (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (domainMeasure U)) :
    OpenBallRestriction.map hCB p (OpenBallRestriction.map hBU p q)=
      OpenBallRestriction.map (hCB.trans hBU) p q := by
  apply Lp.ext
  filter_upwards [OpenBallRestriction.map_ae hCB p (OpenBallRestriction.map hBU p q),
    OpenBallRestriction.transfer_ae hCB (OpenBallRestriction.map_ae hBU p q),
    OpenBallRestriction.map_ae (hCB.trans hBU) p q] with x ho hi ht
  exact ho.trans (hi.trans ht.symm)

theorem norm_mono (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (domainMeasure U)) :
    ‖OpenBallRestriction.map (hCB.trans hBU) p q‖≤‖OpenBallRestriction.map hBU p q‖ := by
  rw [←comp hBU hCB p q]
  exact OpenBallRestriction.norm_map_le hCB p _

end
end YangMillsUniqueness.Spatial.OpenBallRestrictionFunctor
