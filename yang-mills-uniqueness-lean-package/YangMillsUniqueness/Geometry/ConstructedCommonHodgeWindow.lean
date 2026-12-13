import YangMillsUniqueness.Geometry.NormalizedSmallHodgeWindow

/-! One actual normalized window works for BOTH constructed flows.
The first proved small window is shrunk using the second path. Both
uniform smallness conditions hold on the SAME inner window and all
of its children; no common radius or smallness premise is assumed. -/
namespace YangMillsUniqueness.Geometry.ConstructedCommonHodgeWindow
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Gauge WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (d : NormalizedChartTransitionWindow.Data p q b r) (δ : ℝ)

def first : NormalizedChartTransitionWindow.Data p q b r := NormalizedSmallHodgeWindow.window U d δ

def window : NormalizedChartTransitionWindow.Data p q b r :=
  NormalizedSmallHodgeWindow.window V (first U d δ) δ

theorem radius_lt_first : (window U V d δ).radius<(first U d δ).radius :=
  NormalizedSmallHodgeWindow.window_radius V (first U d δ) δ

theorem radius_lt : (window U V d δ).radius<d.radius :=
  (radius_lt_first U V d δ).trans (NormalizedSmallHodgeWindow.window_radius U d δ)

theorem small_left (f : NormalizedChartTransitionWindow.Data p q b r) (hf : f.radius≤(window U V d δ).radius)
    (t : ℝ) (ht : t∈Icc 0 T) :
    NormalizedSmallHodgeWindow.coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour U f t‖^2≤(1/2 : ℝ) :=
  NormalizedSmallHodgeWindow.small_child U d δ f (hf.trans (radius_lt_first U V d δ).le) t ht

theorem small_right (f : NormalizedChartTransitionWindow.Data p q b r) (hf : f.radius≤(window U V d δ).radius)
    (t : ℝ) (ht : t∈Icc 0 T) :
    NormalizedSmallHodgeWindow.coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour V f t‖^2≤(1/2 : ℝ) :=
  NormalizedSmallHodgeWindow.small_child V (first U d δ) δ f hf t ht

def inner : NormalizedChartTransitionWindow.Data p q b r :=
  NormalizedInteriorTransitionWindow.inner (window U V d δ)

theorem inner_radius_le : (inner U V d δ).radius≤(window U V d δ).radius := by
  change (window U V d δ).radius/2≤(window U V d δ).radius
  linarith [(window U V d δ).positive]

theorem inner_small_left (t : ℝ) (ht : t∈Icc 0 T) :
    NormalizedSmallHodgeWindow.coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour U (inner U V d δ) t‖^2≤(1/2 : ℝ) :=
  small_left U V d δ _ (inner_radius_le U V d δ) t ht

theorem inner_small_right (t : ℝ) (ht : t∈Icc 0 T) :
    NormalizedSmallHodgeWindow.coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour V (inner U V d δ) t‖^2≤(1/2 : ℝ) :=
  small_right U V d δ _ (inner_radius_le U V d δ) t ht

end
end YangMillsUniqueness.Geometry.ConstructedCommonHodgeWindow
