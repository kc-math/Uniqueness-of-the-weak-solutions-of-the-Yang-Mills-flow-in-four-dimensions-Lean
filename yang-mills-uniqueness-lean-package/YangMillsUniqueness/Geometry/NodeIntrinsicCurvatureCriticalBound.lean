import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureMeasurability

/-! Actual full-ball curvature critical control for the SAME node,
retaining the covariant derivative and later both intrinsic Gamma slots.
No cutoff-localized time class is substituted for a full-ball norm. -/
namespace YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureCriticalBound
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
local notation "μ" => domainMeasure (ball b r)
local notation "F₂" => NodeSmoothOrbitCurvatureRegularity.component P
local notation "F₄" => NodeIntrinsicCurvatureDerivative.curvatureFour P R B hB hImage hr
local notation "Dcov" => NodeSmoothOrbitCurvatureRegularity.covariant P R B hB
local notation "S" => (SmoothBallSobolev.smoothConstant : ℝ)

def gradient (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  Classical.choose (NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j)

theorem gradient_weak (i j : Fin 4) : WeakGradient (ball b r) (F₂ i j)
    (gradient P R B hB hImage hr i j) :=
  (Classical.choose_spec (NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j)).1

theorem gradient_relation (i j : Fin 4) : ∀ᵐ x ∂μ,
    gradient P R B hB hImage hr i j x+
      WeakNeumannSolver.coefficientBracket (P.connection.two x) (F₂ i j x)=Dcov i j x :=
  (Classical.choose_spec (NodeSmoothOrbitCurvatureRegularity.exists_gradient P R B hB hImage hr i j)).2

theorem norm_curvatureFour_le (i j : Fin 4) : ‖F₄ i j‖≤
    S*(‖gradient P R B hB hImage hr i j‖+(2/r)*‖F₂ i j‖) := by
  have he : F₄ i j=WeakBallCritical.valueFour b hr (F₂ i j)
      (gradient P R B hB hImage hr i j) (gradient_weak P R B hB hImage hr i j) := by
    apply Lp.ext
    exact (NodeIntrinsicCurvatureDerivative.curvatureFour_ae P R B hB hImage hr i j).trans
      (WeakBallCritical.valueFour_ae b hr _ _ _).symm
  rw [he]
  exact WeakBallCritical.norm_valueFour_le b hr _ _ _

theorem covariant_eq_gradient_add_bracket (i j : Fin 4) : Dcov i j=
    gradient P R B hB hImage hr i j+WeakNeumannSolver.bracketL μ P.connection.four (F₄ i j) := by
  apply Lp.ext
  filter_upwards [gradient_relation P R B hB hImage hr i j,
    Lp.coeFn_add (gradient P R B hB hImage hr i j) (WeakNeumannSolver.bracketL μ P.connection.four (F₄ i j)),
    WeakNeumannSolver.bracketL_ae μ P.connection.four (F₄ i j),
    NodeIntrinsicCurvatureDerivative.curvatureFour_ae P R B hB hImage hr i j,
    P.connection.four_ae.trans P.connection.two_ae.symm] with x he ha hb hc hn
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hn]
  exact he.symm

theorem norm_gradient_le (i j : Fin 4) : ‖gradient P R B hB hImage hr i j‖≤
    ‖Dcov i j‖+2*‖P.connection.four‖*‖F₄ i j‖ := by
  have he : gradient P R B hB hImage hr i j=Dcov i j-
      WeakNeumannSolver.bracketL μ P.connection.four (F₄ i j) := by
    rw [covariant_eq_gradient_add_bracket P R B hB hImage hr i j,add_sub_cancel_right]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add_right (WeakNeumannSolver.norm_bracketL_le μ _ _) _)

theorem norm_curvatureFour_le_covariant
    (hsmall : 2*S*‖P.connection.four‖≤(1/2 : ℝ)) (i j : Fin 4) :
    ‖F₄ i j‖≤2*S*(‖Dcov i j‖+(2/r)*‖F₂ i j‖) := by
  have hS := SmoothBallSobolev.smoothConstant.coe_nonneg
  have hg := norm_gradient_le P R B hB hImage hr i j
  have hc := norm_curvatureFour_le P R B hB hImage hr i j
  have hm := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (F₄ i j))
  have hh := mul_le_mul_of_nonneg_left hg hS
  nlinarith

theorem norm_curvatureFour_sq_le_covariant
    (hsmall : 2*S*‖P.connection.four‖≤(1/2 : ℝ)) (i j : Fin 4) :
    ‖F₄ i j‖^2≤8*S^2*(‖Dcov i j‖^2+(2/r)^2*‖F₂ i j‖^2) := by
  have hn := norm_curvatureFour_le_covariant P R B hB hImage hr hsmall i j
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsum : (‖Dcov i j‖+(2/r)*‖F₂ i j‖)^2≤2*(‖Dcov i j‖^2+((2/r)*‖F₂ i j‖)^2) := by
    nlinarith [sq_nonneg (‖Dcov i j‖-(2/r)*‖F₂ i j‖)]
  calc
    _ ≤ (2*S*(‖Dcov i j‖+(2/r)*‖F₂ i j‖))^2 := hs
    _ = 4*S^2*(‖Dcov i j‖+(2/r)*‖F₂ i j‖)^2 := by ring
    _ ≤ 4*S^2*(2*(‖Dcov i j‖^2+((2/r)*‖F₂ i j‖)^2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

def curvatureEnergy : ℝ := ∑ i : Fin 4,∑ j : Fin 4,‖F₂ i j‖^2
def covariantEnergy : ℝ := ∑ i : Fin 4,∑ j : Fin 4,‖Dcov i j‖^2
def criticalEnergy : ℝ := ∑ i : Fin 4,∑ j : Fin 4,‖F₄ i j‖^2

theorem curvatureEnergy_nonneg : 0≤curvatureEnergy P :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem norm_component_le_sqrt (i j : Fin 4) : ‖F₂ i j‖≤Real.sqrt (curvatureEnergy P) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖F₂ i j‖^2≤∑ j' : Fin 4,‖F₂ i j'‖^2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg ‖F₂ i j'‖) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin 4,‖F₂ i j'‖^2)≤curvatureEnergy P :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg ‖F₂ i' j'‖)) (Finset.mem_univ i)
  exact h1.trans h2

theorem curvatureEnergy_eq_native : curvatureEnergy P=‖P.connection.curvature‖^2 := by
  let rows (i : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 μ P.connection.curvature
  have he : HilbertArrayLp.assemble μ 2 rows=P.connection.curvature := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae μ 2 rows,
      ae_all_iff.mpr (fun i : Fin 4 =>
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL P.connection.curvature)] with x ha hp
    rw [ha]
    exact PiLp.ext hp
  have hn := HilbertArrayLp.norm_assemble_two_sq μ rows
  rw [he] at hn
  calc
    curvatureEnergy P=∑ i : Fin 4,‖rows i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j : Fin 4,‖NodeHigherCovariantCurvatureRegularity.component j (rows i)‖^2)=‖rows i‖^2
      exact NodeHigherCovariantCurvatureRegularity.sum_component_norm_sq (rows i)
    _ = _ := hn.symm

theorem criticalEnergy_le_covariant (hsmall : 2*S*‖P.connection.four‖≤(1/2 : ℝ)) :
    criticalEnergy P R B hB hImage hr≤8*S^2*(covariantEnergy P R B hB+(2/r)^2*curvatureEnergy P) := by
  have h := Finset.sum_le_sum (fun (i : Fin 4) (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (fun (j : Fin 4) (_ : j∈Finset.univ) =>
      norm_curvatureFour_sq_le_covariant P R B hB hImage hr hsmall i j))
  simpa only [criticalEnergy,covariantEnergy,curvatureEnergy,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc] using h

section Metric
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U)
local notation "Γ" => NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s
local notation "M₁" => NodeIntrinsicCurvatureDerivative.firstMetric s hBU P R B hB
local notation "C₁" => NodeHigherCovariantCurvatureRegularity.first P R B hB
local notation "Y" => NodeIntrinsicCriticalSobolev.firstEnergy s hBU P R B hB

theorem norm_gamma_curvature_le (l n a i j : Fin 4) :
    ‖NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n a (F₂ i j)‖≤
      Γ*Real.sqrt (curvatureEnergy P) := by
  have hγ : NodeIntrinsicCurvatureDerivative.gammaBound (rank := rank) s hBU l n a≤Γ :=
    (NodeIntrinsicCriticalSobolev.gammaBound_eq_parent s hBU l n a).trans_le
      (NodeIntrinsicCriticalSobolev.parentGamma_le_total s l n a)
  exact (NodeIntrinsicCurvatureDerivative.norm_gammaMultiply_le s hBU 2 l n a _).trans
    (mul_le_mul hγ (norm_component_le_sqrt P i j) (norm_nonneg _) (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))

theorem norm_gamma_curvature_sum_le (n a : Fin 4) (f : Fin 4 → Fin 4×Fin 4) :
    ‖∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n a (F₂ (f l).1 (f l).2)‖≤
      4*(Γ*Real.sqrt (curvatureEnergy P)) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => norm_gamma_curvature_le P s hBU l n a (f l).1 (f l).2)).trans_eq (by simp))

theorem norm_coordinate_first_le (i j k : Fin 4) :
    ‖C₁ i j k‖≤‖M₁ i j k‖+8*Γ*Real.sqrt (curvatureEnergy P) := by
  have he : C₁ i j k=M₁ i j k+
      (∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l k i (F₂ l j))+
        ∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l k j (F₂ i l) := by
    unfold NodeIntrinsicCurvatureDerivative.firstMetric
    abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_right
      (norm_gamma_curvature_sum_le P s hBU k i (fun l => (l,j))) _))
        (norm_gamma_curvature_sum_le P s hBU k j (fun l => (i,l))))).trans_eq (by ring)

theorem norm_coordinate_first_sq_le (i j k : Fin 4) :
    ‖C₁ i j k‖^2≤3*‖M₁ i j k‖^2+96*Γ^2*curvatureEnergy P := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_coordinate_first_le P R B hB s hBU i j k) 2
  have he := Real.sq_sqrt (curvatureEnergy_nonneg P)
  nlinarith [sq_nonneg (‖M₁ i j k‖-4*Γ*Real.sqrt (curvatureEnergy P))]

theorem covariantEnergy_le_intrinsic :
    covariantEnergy P R B hB≤3*Y+6144*Γ^2*curvatureEnergy P := by
  have h := Finset.sum_le_sum (fun (i : Fin 4) (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (fun (j : Fin 4) (_ : j∈Finset.univ) =>
      Finset.sum_le_sum (fun (k : Fin 4) (_ : k∈Finset.univ) => norm_coordinate_first_sq_le P R B hB s hBU i j k)))
  have he : covariantEnergy P R B hB=∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖C₁ i j k‖^2 := by
    unfold covariantEnergy
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      (NodeHigherCovariantCurvatureRegularity.sum_component_norm_sq (Dcov i j)).symm))
  rw [he]
  apply h.trans_eq
  simp only [NodeIntrinsicCriticalSobolev.firstEnergy,Fintype.sum_prod_type,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
  ring

theorem criticalEnergy_le_intrinsic (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    criticalEnergy P R B hB hImage hr≤8*S^2*
      (3*Y+(6144*Γ^2+(2/r)^2)*curvatureEnergy P) := by
  have hs : 2*S*‖P.connection.four‖≤(1/2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans (ConstructedHigherCurvatureMeasurability.uniform_smallness rank)
  exact (criticalEnergy_le_covariant P R B hB hImage hr hs).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left (covariantEnergy_le_intrinsic P R B hB s hBU) _) (by positivity)).trans_eq (by ring))

theorem criticalEnergy_le_native (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    criticalEnergy P R B hB hImage hr≤8*S^2*
      (3*Y+(6144*Γ^2+(2/r)^2)*‖P.connection.curvature‖^2) := by
  rw [←curvatureEnergy_eq_native P]
  exact criticalEnergy_le_intrinsic P R B hB hImage hr s hBU hP

end Metric
end
end YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureCriticalBound
