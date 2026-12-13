import YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge
import YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow
import YangMillsUniqueness.Analysis.LpZeroExtensionLinear
import YangMillsUniqueness.Analysis.UniformLocalL4

/-! The SAME continuous L4 connection path is uniformly small on an
actual smaller normalized window. A fixed parent pullback is extended
isometrically as an L4 field. Compact L4 uniform absolute continuity and
exact parent/child representative identities derive any positive target
smallness, without strengthening the physical regularity assumptions. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedLocalSmallness
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hw" => NormalizedChartTransitionWindow.window_image d

def globalConnection (t : ℝ) : Lp (CoefficientFiber rank) 4 (volume : Measure Domain) :=
  LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 4 (ConstructedNormalizedCompactHodge.connectionFour O d t)

theorem continuous_connectionFour : Continuous (ConstructedNormalizedCompactHodge.connectionFour O d) := by
  have ha := O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))
  exact (NonlinearChartDifferential.pullL (w).toWindow (ConstructedGaugeChart.image_measure_le (w).toWindow hw)
    4 (by norm_num)).continuous.comp ha

theorem continuous_globalConnection : Continuous (globalConnection O d) :=
  (LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 4).continuous.comp (continuous_connectionFour O d)

theorem globalConnection_ae (t : ℝ) : globalConnection O d t =ᵐ[volume]
    (w).U.indicator (ConstructedNormalizedCompactHodge.connectionFour O d t) :=
  LpZeroExtensionLinear.map_ae volume (w).U (w).open_patch.measurableSet 4 _

theorem child_ae_global (e : NormalizedChartTransitionWindow.Data p q b r) (he : e.radius≤d.radius) (t : ℝ) :
    ConstructedNormalizedCompactHodge.connectionFour O e t =ᵐ[(NormalizedChartTransitionWindow.window e).sourceMeasure] globalConnection O d t := by
  have hμ : (NormalizedChartTransitionWindow.window e).sourceMeasure≤(w).sourceMeasure :=
    Measure.restrict_mono_set volume (ball_subset_ball he)
  have hp := (NonlinearChartDifferential.pullL_ae (w).toWindow (ConstructedGaugeChart.image_measure_le (w).toWindow hw)
    4 (by norm_num) (O.node (projIcc 0 T hT.le t)).connection.four).filter_mono (ae_mono hμ)
  filter_upwards [NonlinearChartDifferential.pullL_ae (NormalizedChartTransitionWindow.window e).toWindow
      (ConstructedGaugeChart.image_measure_le (NormalizedChartTransitionWindow.window e).toWindow (NormalizedChartTransitionWindow.window_image e))
      4 (by norm_num) (O.node (projIcc 0 T hT.le t)).connection.four,
    ae_restrict_of_ae (globalConnection_ae O d t),hp,
    ae_restrict_mem (NormalizedChartTransitionWindow.window e).open_patch.measurableSet] with y hc hg hp hy
  change ConstructedNormalizedCompactHodge.connectionFour O e t y=_ at hc
  change ConstructedNormalizedCompactHodge.connectionFour O d t y=_ at hp
  have hparent : y∈(w).U := ball_subset_ball he hy
  rw [hc,hg,indicator_of_mem hparent _,hp]
  rfl

theorem child_norm_eq (e : NormalizedChartTransitionWindow.Data p q b r) (he : e.radius≤d.radius) (t : ℝ) :
    ‖ConstructedNormalizedCompactHodge.connectionFour O e t‖=
      (eLpNorm (globalConnection O d t) 4 (volume.restrict (ball (0 : Domain) e.radius))).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (child_ae_global O d e he t)]
  rfl

theorem child_norm_le (e : NormalizedChartTransitionWindow.Data p q b r) (he : e.radius≤d.radius) (t : ℝ) :
    ‖ConstructedNormalizedCompactHodge.connectionFour O e t‖≤‖ConstructedNormalizedCompactHodge.connectionFour O d t‖ := by
  rw [child_norm_eq O d e he t]
  have hnorm : ‖globalConnection O d t‖=‖ConstructedNormalizedCompactHodge.connectionFour O d t‖ :=
    LpZeroExtensionLinear.norm_map volume (w).U (w).open_patch.measurableSet 4 _
  rw [←hnorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp (globalConnection O d t)).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem exists_small_window {ε : ℝ} (hε : 0<ε) :
    ∃ e : NormalizedChartTransitionWindow.Data p q b r,e.radius<d.radius ∧
      ∀ t∈Icc (0 : ℝ) T,‖ConstructedNormalizedCompactHodge.connectionFour O e t‖<ε := by
  obtain ⟨R,hR,hsmall⟩ := UniformLocalL4.continuousOn_uniform_small_ball isCompact_Icc
    (continuous_globalConnection O d).continuousOn (0 : Domain) hε
  let R₀ := min (R/2) (d.radius/2)
  have hR₀ : 0<R₀ := lt_min (div_pos hR (by norm_num)) (div_pos d.positive (by norm_num))
  have hR₀d : R₀<d.radius := (min_le_right _ _).trans_lt (by linarith [d.positive])
  have hR₀R : R₀≤R := (min_le_left _ _).trans (by linarith)
  let e := NormalizedInteriorTransitionWindow.restrict d R₀ hR₀ hR₀d
  refine ⟨e,hR₀d,?_⟩
  intro t ht
  rw [child_norm_eq O d e hR₀d.le t]
  apply ENNReal.toReal_lt_of_lt_ofReal
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (ball_subset_ball hR₀R))).trans_lt (hsmall t ht)

theorem exists_small_window_all_children {ε : ℝ} (hε : 0<ε) :
    ∃ e : NormalizedChartTransitionWindow.Data p q b r,e.radius<d.radius ∧
      ∀ f : NormalizedChartTransitionWindow.Data p q b r,f.radius≤e.radius →
        ∀ t∈Icc (0 : ℝ) T,‖ConstructedNormalizedCompactHodge.connectionFour O f t‖<ε := by
  obtain ⟨e,he,hs⟩ := exists_small_window O d hε
  exact ⟨e,he,fun f hf t ht => (child_norm_le O e f hf t).trans_lt (hs t ht)⟩

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedLocalSmallness
