import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev

/-! Actual coordinate D_AF critical energy differs from the SAME intrinsic
M critical energy by BOTH bounded curvature-slot GammaF terms. This is a
static full-ball statement, not a final comparison/time estimate. -/
namespace YangMillsUniqueness.Geometry.NodeIntrinsicCoordinateCriticalBound
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB) (hr : 0<r)
local notation "F₄" => NodeIntrinsicCurvatureDerivative.curvatureFour P R B hB hImage hr
local notation "C₄" => NodeHigherCovariantCurvatureRegularity.critical P R B hB hImage hr

def curvatureCriticalEnergy : ℝ := ∑ i : Fin 4,∑ j : Fin 4,‖F₄ i j‖^2

def coordinateCriticalEnergy : ℝ := ∑ a : NodeIntrinsicCriticalSobolev.Triple,‖C₄ a.1 a.2.1 a.2.2‖^2

theorem curvatureCriticalEnergy_nonneg : 0≤curvatureCriticalEnergy P R B hB hImage hr :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem norm_curvatureFour_le_sqrt (i j : Fin 4) :
    ‖F₄ i j‖≤Real.sqrt (curvatureCriticalEnergy P R B hB hImage hr) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖F₄ i j‖^2≤∑ j' : Fin 4,‖F₄ i j'‖^2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg ‖F₄ i j'‖) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin 4,‖F₄ i j'‖^2)≤curvatureCriticalEnergy P R B hB hImage hr :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg ‖F₄ i' j'‖)) (Finset.mem_univ i)
  exact h1.trans h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U)
local notation "Γ" => NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s
local notation "M₄" => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU P R B hB hImage hr
local notation "EF" => curvatureCriticalEnergy P R B hB hImage hr
local notation "EC" => coordinateCriticalEnergy P R B hB hImage hr
local notation "EM" => NodeIntrinsicCriticalSobolev.criticalEnergy s hBU P R B hB hImage hr

theorem norm_gamma_curvatureFour_le (l n a i j : Fin 4) :
    ‖NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 4 l n a (F₄ i j)‖≤Γ*Real.sqrt EF := by
  have hγ : NodeIntrinsicCurvatureDerivative.gammaBound (rank := rank) s hBU l n a≤Γ :=
    (NodeIntrinsicCriticalSobolev.gammaBound_eq_parent s hBU l n a).trans_le
      (NodeIntrinsicCriticalSobolev.parentGamma_le_total s l n a)
  exact (NodeIntrinsicCurvatureDerivative.norm_gammaMultiply_le s hBU 4 l n a _).trans
    (mul_le_mul hγ (norm_curvatureFour_le_sqrt P R B hB hImage hr i j) (norm_nonneg _)
      (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))

theorem norm_gamma_curvatureFour_sum_le (n a : Fin 4) (f : Fin 4 → Fin 4×Fin 4) :
    ‖∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 4 l n a (F₄ (f l).1 (f l).2)‖≤
      4*(Γ*Real.sqrt EF) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ =>
    norm_gamma_curvatureFour_le P R B hB hImage hr s hBU l n a (f l).1 (f l).2)).trans_eq (by simp))

theorem coordinate_eq_intrinsic_add_gamma (i j k : Fin 4) : C₄ i j k=M₄ i j k+
    (∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 4 l k i (F₄ l j))+
      ∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 4 l k j (F₄ i l) := by
  unfold NodeIntrinsicCurvatureDerivative.firstMetricFour
  abel

theorem norm_coordinateCritical_le (i j k : Fin 4) : ‖C₄ i j k‖≤‖M₄ i j k‖+8*Γ*Real.sqrt EF := by
  rw [coordinate_eq_intrinsic_add_gamma P R B hB hImage hr s hBU i j k]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_right
      (norm_gamma_curvatureFour_sum_le P R B hB hImage hr s hBU k i (fun l => (l,j))) _))
        (norm_gamma_curvatureFour_sum_le P R B hB hImage hr s hBU k j (fun l => (i,l))))).trans_eq (by ring)

theorem norm_coordinateCritical_sq_le (i j k : Fin 4) : ‖C₄ i j k‖^2≤3*‖M₄ i j k‖^2+96*Γ^2*EF := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_coordinateCritical_le P R B hB hImage hr s hBU i j k) 2
  have he := Real.sq_sqrt (curvatureCriticalEnergy_nonneg P R B hB hImage hr)
  nlinarith [sq_nonneg (‖M₄ i j k‖-4*Γ*Real.sqrt EF)]

theorem coordinateCriticalEnergy_le_intrinsic : EC≤3*EM+6144*Γ^2*EF := by
  have h := Finset.sum_le_sum (fun (a : NodeIntrinsicCriticalSobolev.Triple) (_ : a∈Finset.univ) =>
    norm_coordinateCritical_sq_le P R B hB hImage hr s hBU a.1 a.2.1 a.2.2)
  apply h.trans_eq
  simp only [NodeIntrinsicCriticalSobolev.criticalEnergy,NodeIntrinsicCriticalSobolev.Triple,
    Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.mul_sum]
  norm_num only [Fintype.card_prod,Fintype.card_fin]
  ring

end
end YangMillsUniqueness.Geometry.NodeIntrinsicCoordinateCriticalBound
