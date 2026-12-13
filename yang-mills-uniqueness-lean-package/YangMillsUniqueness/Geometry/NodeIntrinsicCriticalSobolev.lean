import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureMeasurability

/-! A local critical Sobolev estimate for the SAME intrinsic curvature
derivative and its second derivative. The Christoffel bound uses the
unchanged compact parent window and is independent of the physical ball.
Only the already proved uniform small-node bound is absorbed. -/
namespace YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric MetricChristoffelCurvature
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

abbrev Triple := Fin 4 × Fin 4 × Fin 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {rank : ℕ}

def parentGamma (l i j : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) s.window (fun x => christoffel (metric p) x l i j)

theorem parentGamma_nonneg (l i j : Fin 4) : 0≤parentGamma (rank := rank) s l i j :=
  CompactScalarGradient.bound_nonneg _ _

def gammaTotal : ℝ := ∑ a : Triple,parentGamma (rank := rank) s a.1 a.2.1 a.2.2
def gammaConstant : ℝ := 384*gammaTotal (rank := rank) s

theorem gammaTotal_nonneg : 0≤gammaTotal (rank := rank) s :=
  Finset.sum_nonneg (fun a _ => parentGamma_nonneg s a.1 a.2.1 a.2.2)

theorem parentGamma_le_total (l i j : Fin 4) : parentGamma (rank := rank) s l i j≤gammaTotal (rank := rank) s :=
  Finset.single_le_sum (fun a _ => parentGamma_nonneg s a.1 a.2.1 a.2.2) (Finset.mem_univ (l,i,j))

theorem gammaConstant_nonneg : 0≤gammaConstant (rank := rank) s :=
  mul_nonneg (by norm_num) (gammaTotal_nonneg s)

variable {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank} (hBU : ball b r⊆s.U)

theorem gammaBound_eq_parent (l i j : Fin 4) :
    NodeIntrinsicCurvatureDerivative.gammaBound (rank := rank) s hBU l i j=parentGamma (rank := rank) s l i j := rfl

theorem gammaConstant_subpatch :
    gammaConstant (rank := rank) (MetricPatchSubdomain.patch s isOpen_ball hBU)=gammaConstant (rank := rank) s := rfl

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
local notation "μ" => domainMeasure (ball b r)
local notation "M₁" => NodeIntrinsicCurvatureDerivative.firstMetric s hBU P R B hB
local notation "N₂" => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P R B hB
local notation "CΓ" => NodeIntrinsicCurvatureDerivative.secondCorrection s hBU P R B hB

def firstEnergy : ℝ := ∑ a : Triple,‖M₁ a.1 a.2.1 a.2.2‖^2
def secondEnergy : ℝ := ∑ a : Triple,‖N₂ a.1 a.2.1 a.2.2‖^2
def correctionEnergy : ℝ := ∑ a : Triple,‖CΓ a.1 a.2.1 a.2.2‖^2

theorem firstEnergy_nonneg : 0≤firstEnergy s hBU P R B hB :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_first_le_sqrt (i j k : Fin 4) : ‖M₁ i j k‖≤Real.sqrt (firstEnergy s hBU P R B hB) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun a _ => sq_nonneg ‖M₁ a.1 a.2.1 a.2.2‖)
    (Finset.mem_univ (i,j,k)))

theorem norm_gamma_first_le (l n a i j k : Fin 4) :
    ‖NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n a (M₁ i j k)‖≤
      gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB) := by
  have hγ : NodeIntrinsicCurvatureDerivative.gammaBound (rank := rank) s hBU l n a≤gammaTotal (rank := rank) s :=
    (gammaBound_eq_parent s hBU l n a).trans_le (parentGamma_le_total s l n a)
  exact (NodeIntrinsicCurvatureDerivative.norm_gammaMultiply_le s hBU 2 l n a _).trans
    (mul_le_mul hγ (norm_first_le_sqrt s hBU P R B hB i j k) (norm_nonneg _) (gammaTotal_nonneg s))

theorem norm_gamma_sum_le (n a : Fin 4) (f : Fin 4 → Triple) :
    ‖∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n a
      (M₁ (f l).1 (f l).2.1 (f l).2.2)‖≤
        4*(gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB)) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ =>
    norm_gamma_first_le s hBU P R B hB l n a (f l).1 (f l).2.1 (f l).2.2)).trans_eq (by simp))

theorem norm_correction_le (i j k : Fin 4) : ‖CΓ i j k‖≤
    48*gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB) := by
  apply (HilbertArrayLp.norm_assemble_le_sum μ 2 _).trans
  calc
    _ ≤ ∑ _n : Fin 4,
        (4*(gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB))+
         4*(gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB))+
         4*(gammaTotal (rank := rank) s*Real.sqrt (firstEnergy s hBU P R B hB))) := by
      apply Finset.sum_le_sum
      intro n _
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          (norm_gamma_sum_le s hBU P R B hB n k (fun l => (i,j,l)))
          (norm_gamma_sum_le s hBU P R B hB n i (fun l => (l,j,k)))))
        (norm_gamma_sum_le s hBU P R B hB n j (fun l => (i,l,k))))
    _ = _ := by simp;ring

theorem correctionEnergy_le : correctionEnergy s hBU P R B hB≤
    (gammaConstant (rank := rank) s)^2*firstEnergy s hBU P R B hB := by
  have hb (a : Triple) : ‖CΓ a.1 a.2.1 a.2.2‖^2≤
      48^2*(gammaTotal (rank := rank) s)^2*firstEnergy s hBU P R B hB := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_correction_le s hBU P R B hB a.1 a.2.1 a.2.2) 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (firstEnergy_nonneg s hBU P R B hB)] at hh
    exact hh
  exact (Finset.sum_le_sum (fun a _ => hb a)).trans_eq (by simp [gammaConstant];ring)

variable (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "M₄" => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU P R B hB hImage
local notation "D₁" => NodeIntrinsicCurvatureDerivative.firstGradient s hBU P R B hB hImage

theorem norm_gradient_le (hr : 0<r) (i j k : Fin 4) :
    ‖D₁ hr i j k‖≤‖N₂ i j k‖+‖CΓ i j k‖+2*‖P.connection.four‖*‖M₄ hr i j k‖ := by
  have he : NodeIntrinsicCurvatureDerivative.firstGaugeCovariant s hBU P R B hB i j k=
      N₂ i j k+CΓ i j k := by
    dsimp only [NodeIntrinsicCurvatureDerivative.secondMetric]
    abel
  change ‖NodeIntrinsicCurvatureDerivative.firstGaugeCovariant s hBU P R B hB i j k-
    WeakNeumannSolver.bracketL μ P.connection.four (M₄ hr i j k)‖≤_
  exact (norm_sub_le _ _).trans (add_le_add ((congrArg norm he).trans_le (norm_add_le _ _))
    (WeakNeumannSolver.norm_bracketL_le μ _ _))

theorem weak_sobolev (hr : 0<r) (i j k : Fin 4) :
    ‖M₄ hr i j k‖≤(SmoothBallSobolev.smoothConstant : ℝ)*(‖D₁ hr i j k‖+(2/r)*‖M₁ i j k‖) := by
  have hw := NodeIntrinsicCurvatureDerivative.firstGradient_weak s hBU P R B hB hImage hr i j k
  have he : M₄ hr i j k=WeakBallCritical.valueFour b hr (M₁ i j k) (D₁ hr i j k) hw :=
    Lp.ext ((NodeIntrinsicCurvatureDerivative.firstMetricFour_ae s hBU P R B hB hImage hr i j k).trans
      (WeakBallCritical.valueFour_ae b hr _ _ hw).symm)
  rw [he]
  exact WeakBallCritical.norm_valueFour_le b hr _ _ hw

theorem norm_critical_le (hr : 0<r)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*‖P.connection.four‖≤(1/2 : ℝ)) (i j k : Fin 4) :
    ‖M₄ hr i j k‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*
      (‖N₂ i j k‖+‖CΓ i j k‖+(2/r)*‖M₁ i j k‖) := by
  have hS := SmoothBallSobolev.smoothConstant.coe_nonneg
  have hg := norm_gradient_le s hBU P R B hB hImage hr i j k
  have hc := weak_sobolev s hBU P R B hB hImage hr i j k
  have hm := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (M₄ hr i j k))
  have hh := mul_le_mul_of_nonneg_left hg hS
  nlinarith

private theorem square_three (a b c : ℝ) : (a+b+c)^2≤3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem norm_critical_sq_le (hr : 0<r)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*‖P.connection.four‖≤(1/2 : ℝ)) (i j k : Fin 4) :
    ‖M₄ hr i j k‖^2≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (‖N₂ i j k‖^2+‖CΓ i j k‖^2+(2/r)^2*‖M₁ i j k‖^2) := by
  have hn := norm_critical_le s hBU P R B hB hImage hr hsmall i j k
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have ht := square_three ‖N₂ i j k‖ ‖CΓ i j k‖ ((2/r)*‖M₁ i j k‖)
  calc
    _ ≤ (2*(SmoothBallSobolev.smoothConstant : ℝ)*(‖N₂ i j k‖+‖CΓ i j k‖+(2/r)*‖M₁ i j k‖))^2 := hs
    _ = 4*(SmoothBallSobolev.smoothConstant : ℝ)^2*(‖N₂ i j k‖+‖CΓ i j k‖+(2/r)*‖M₁ i j k‖)^2 := by ring
    _ ≤ 4*(SmoothBallSobolev.smoothConstant : ℝ)^2*(3*(‖N₂ i j k‖^2+‖CΓ i j k‖^2+((2/r)*‖M₁ i j k‖)^2)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

def criticalEnergy (hr : 0<r) : ℝ := ∑ a : Triple,‖M₄ hr a.1 a.2.1 a.2.2‖^2

theorem criticalEnergy_le (hr : 0<r)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*‖P.connection.four‖≤(1/2 : ℝ)) :
    criticalEnergy s hBU P R B hB hImage hr≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy s hBU P R B hB+
        ((gammaConstant (rank := rank) s)^2+4/r^2)*firstEnergy s hBU P R B hB) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (a : Triple) _ =>
    norm_critical_sq_le s hBU P R B hB hImage hr hsmall a.1 a.2.1 a.2.2)
  have hsum : criticalEnergy s hBU P R B hB hImage hr≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy s hBU P R B hB+correctionEnergy s hBU P R B hB+(2/r)^2*firstEnergy s hBU P R B hB) := by
    simpa only [criticalEnergy,secondEnergy,correctionEnergy,firstEnergy,Finset.sum_add_distrib,←Finset.mul_sum] using hs
  have hc := mul_le_mul_of_nonneg_left (correctionEnergy_le s hBU P R B hB)
    (by positivity : 0≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2)
  have he : (2/r)^2=4/r^2 := by ring
  rw [he] at hsum
  nlinarith

theorem criticalEnergy_le_uniform (hr : 0<r) (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    criticalEnergy s hBU P R B hB hImage hr≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy s hBU P R B hB+
        ((gammaConstant (rank := rank) s)^2+4/r^2)*firstEnergy s hBU P R B hB) :=
  criticalEnergy_le s hBU P R B hB hImage hr
    ((mul_le_mul_of_nonneg_left hP (by positivity)).trans (ConstructedHigherCurvatureMeasurability.uniform_smallness rank))

include hImage in
theorem norm_first_source (hr : 0<r) (i j k : Fin 4) :
    ‖M₁ i j k‖=(eLpNorm (fun x => derivativeCurvature (metric p) B x k i j) 2 μ).toReal := by
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  have hm : AEStronglyMeasurable (fun x => derivativeCurvature (metric p) B x k i j) μ :=
    (((NodeIntrinsicCurvatureDerivative.sourceFirst_smooth (p := p) B hB i j k).continuousOn).mono
      (fun x hx => s.patch_target (hBU hx))).aestronglyMeasurable measurableSet_ball
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hm
  filter_upwards [NodeIntrinsicCurvatureDerivative.firstMetricFour_ae s hBU P R B hB hImage hr i j k,
    NodeIntrinsicCurvatureDerivative.firstMetricFour_source_norm_ae s hBU P R B hB hImage hr i j k]
    with x hvalue hnorm
  exact hvalue ▸ hnorm

include hImage in
theorem firstEnergy_source (hr : 0<r) :
    firstEnergy s hBU P R B hB=
      ∑ a : Triple,(eLpNorm (fun x => derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1) 2 μ).toReal^2 := by
  apply Finset.sum_congr rfl
  intro a _
  rw [norm_first_source s hBU P R B hB hImage hr a.1 a.2.1 a.2.2]

include hImage in
theorem secondEnergy_source (hr : 0<r) :
    secondEnergy s hBU P R B hB=
      ∑ a : Triple,(eLpNorm (fun x => WithLp.toLp 2 (fun n : Fin 4 =>
        NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x a.1 a.2.1 a.2.2 n)) 2 μ).toReal^2 := by
  apply Finset.sum_congr rfl
  intro a _
  rw [NodeIntrinsicCurvatureDerivative.norm_secondMetric_source s hBU P R B hB hImage hr a.1 a.2.1 a.2.2]

theorem criticalEnergy_source (hr : 0<r) :
    criticalEnergy s hBU P R B hB hImage hr=
      ∑ a : Triple,(eLpNorm (fun x => derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1) 4 μ).toReal^2 := by
  apply Finset.sum_congr rfl
  intro a _
  rw [NodeIntrinsicCurvatureDerivative.norm_firstMetricFour_source s hBU P R B hB hImage hr a.1 a.2.1 a.2.2]

include hImage hBU in
/-- The estimate on the actual intrinsic source derivatives, derived from the
same rough gauge and the actual small Coulomb node, with no intrinsic PDE premise. -/
theorem source_criticalEnergy_le_uniform (hr : 0<r)
    (hP : ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    (∑ a : Triple,(eLpNorm (fun x => derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1) 4 μ).toReal^2)≤
      12*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ((∑ a : Triple,(eLpNorm (fun x => WithLp.toLp 2 (fun n : Fin 4 =>
        NodeIntrinsicCurvatureDerivative.secondSource (p := p) B x a.1 a.2.1 a.2.2 n)) 2 μ).toReal^2)+
       ((gammaConstant (rank := rank) s)^2+4/r^2)*
         ∑ a : Triple,(eLpNorm (fun x => derivativeCurvature (metric p) B x a.2.2 a.1 a.2.1) 2 μ).toReal^2) := by
  rw [←criticalEnergy_source s hBU P R B hB hImage hr,
    ←firstEnergy_source s hBU P R B hB hImage hr,←secondEnergy_source s hBU P R B hB hImage hr]
  exact criticalEnergy_le_uniform s hBU P R B hB hImage hr hP

end
end YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
