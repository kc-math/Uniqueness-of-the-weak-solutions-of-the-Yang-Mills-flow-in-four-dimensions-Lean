import YangMillsUniqueness.Geometry.GeometricPhysicalIntrinsicFirstTime
import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev
import YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery

/-! Quantitative control of the SAME intrinsic cutoff curvature energy by
its constructed physical H1 graph and actual native curvature values.
The cutoff derivative, connection bracket and both Christoffel slots remain. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalFirstEnergyComparison
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4

private theorem entry_le_sum {J : Type*} [Fintype J] (f : J → ℝ) (hf : ∀ j,0≤f j) (j : J) :
    f j≤∑ k,f k := Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)

private theorem norm_apply_entry_le_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (q : Pair → E) (z : Pair) :
    ‖L (q z)‖≤‖L‖*(∑ v,‖q v‖) :=
  (L.le_opNorm (q z)).trans (mul_le_mul_of_nonneg_left
    (entry_le_sum (fun v => ‖q v‖) (fun _ => norm_nonneg _) z) (norm_nonneg L))

private theorem sum_three_le (f : Fin 4 → Fin 4 → Fin 4 → ℝ) (C : ℝ)
    (hf : ∀ n j k,f n j k≤C) : (∑ n,∑ j,∑ k,f n j k)≤64*C := by
  have hs : (∑ n,∑ j,∑ k,f n j k)≤∑ _n : Fin 4,∑ _j : Fin 4,∑ _k : Fin 4,C :=
    Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hf n j k)))
  exact hs.trans_eq (by simp;ring)

private theorem norm_component_le {rank : ℕ} {b : Domain} {r : ℝ}
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) (n : Fin 4) :
    ‖NodeHigherCovariantCurvatureRegularity.component n Q‖≤‖Q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←NodeHigherCovariantCurvatureRegularity.sum_component_norm_sq Q]
  exact entry_le_sum (fun k => ‖NodeHigherCovariantCurvatureRegularity.component k Q‖^2)
    (fun _ => sq_nonneg _) n

private theorem two_sums_sq_le (h k : Pair → ℝ) :
    ((∑ z,h z)+(∑ z,k z))^2≤32*((∑ z,h z^2)+(∑ z,k z^2)) := by
  have hh := FiniteReactionAbsorption.sum_sq_le_card h
  have hk := FiniteReactionAbsorption.sum_sq_le_card k
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hh hk
  nlinarith [sq_nonneg ((∑ z,h z)-(∑ z,k z))]

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "s" => CompactBundleCover.patches i
local notation "P" => GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr
local notation "F" => ConstructedCurvatureGradientFields.value O
local notation "V" => GeometricPhysicalIntrinsicFirstTime.value G c i hBU u O d φ hφ hpositive hr
local notation "D" => GeometricPhysicalIntrinsicFirstTime.gradient G c i hBU u O d φ hφ hpositive hr
local notation "Q" => GeometricPhysicalIntrinsicFirstTime.critical G c i hBU u O d φ hφ hpositive hr
local notation "J" => GeometricPhysicalIntrinsicFirstTime.intrinsic G c i hBU u O d φ hφ hpositive hr

def valueOperator : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball b r)).comp GlobalSobolevGraph.value
def gradientOperator : GlobalSobolevGraph.Space rank →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  (LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball b r)).comp GlobalSobolevGraph.gradient
def criticalOperator : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 4 μ :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (ball b r)).comp GlobalSobolevCritical.valueFour

def graphCoefficient : ℝ :=
  ‖gradientOperator (rank := rank) (b := b) (r := r)‖+
    2*UniformSmoothCoulombBall.rho rank*‖criticalOperator (rank := rank) (b := b) (r := r)‖+
    8*NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*‖valueOperator (rank := rank) (b := b) (r := r)‖
def valueCoefficient : ℝ :=
  ‖SmoothBallMultiplier.derivativeTerm (rank := rank) b r φ (show ContDiff ℝ 1 φ from φ.contDiff)‖

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem graphCoefficient_nonneg : 0≤graphCoefficient (rank := rank) G c i (b := b) (r := r) := by
  have hρ := (UniformSmoothCoulombBall.rho_pos rank).le
  have hΓ := NodeIntrinsicCriticalSobolev.gammaTotal_nonneg (rank := rank) s
  unfold graphCoefficient
  positivity
theorem valueCoefficient_nonneg : 0≤valueCoefficient (rank := rank) (b := b) (r := r) φ := norm_nonneg _

def graphNormSum (t : ℝ) : ℝ := ∑ z : Pair,‖P z.1 z.2 t‖
def curvatureNormSum (t : ℝ) : ℝ := ∑ z : Pair,‖F z.1 z.2 t‖
def graphEnergy (t : ℝ) : ℝ := ∑ z : Pair,‖P z.1 z.2 t‖^2
def curvatureEnergy (t : ℝ) : ℝ := ∑ z : Pair,‖F z.1 z.2 t‖^2

theorem norm_value_le (j k : Fin 4) (t : ℝ) :
    ‖V j k t‖≤‖valueOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t := by
  exact norm_apply_entry_le_sum (valueOperator (rank := rank) (b := b) (r := r))
    (fun z : Pair => P z.1 z.2 t) (j,k)

theorem norm_gradient_le (j k : Fin 4) (t : ℝ) :
    ‖D j k t‖≤‖gradientOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t := by
  exact norm_apply_entry_le_sum (gradientOperator (rank := rank) (b := b) (r := r))
    (fun z : Pair => P z.1 z.2 t) (j,k)

theorem norm_critical_le (j k : Fin 4) (t : ℝ) :
    ‖Q j k t‖≤‖criticalOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t := by
  exact norm_apply_entry_le_sum (criticalOperator (rank := rank) (b := b) (r := r))
    (fun z : Pair => P z.1 z.2 t) (j,k)

theorem norm_derivativeTerm_le (j k : Fin 4) (t : ℝ) :
    ‖GeometricPhysicalIntrinsicFirstTime.derivativeTerm G c i hBU u O φ j k t‖≤
      valueCoefficient (rank := rank) (b := b) (r := r) φ*curvatureNormSum G c i hBU u O t := by
  exact ((SmoothBallMultiplier.derivativeTerm (rank := rank) b r φ (show ContDiff ℝ 1 φ from φ.contDiff)).le_opNorm (F j k t)).trans
    (mul_le_mul_of_nonneg_left (entry_le_sum (fun z : Pair => ‖F z.1 z.2 t‖) (fun _ => norm_nonneg _) (j,k)) (norm_nonneg _))

theorem norm_bracket_le (j k : Fin 4) (t : ℝ) :
    ‖GeometricPhysicalIntrinsicFirstTime.bracket G c i hBU u O d φ hφ hpositive hr j k t‖≤
      (2*UniformSmoothCoulombBall.rho rank*‖criticalOperator (rank := rank) (b := b) (r := r)‖)*
        graphNormSum G c i hBU u O d φ hφ hpositive hr t := by
  have hρ := (UniformSmoothCoulombBall.rho_pos rank).le
  change ‖WeakNeumannSolver.bracketL μ _ (Q j k t)‖≤_
  have ha : 2*‖(O.node (projIcc 0 T hT.le t)).connection.four‖*‖Q j k t‖≤
      2*UniformSmoothCoulombBall.rho rank*‖Q j k t‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (O.small (projIcc 0 T hT.le t)) (by norm_num)) (norm_nonneg (Q j k t))
  exact ((WeakNeumannSolver.norm_bracketL_le μ _ _).trans ha).trans
    ((mul_le_mul_of_nonneg_left (norm_critical_le G c i hBU u O d φ hφ hpositive hr j k t) (by positivity)).trans_eq (by ring))

theorem norm_gamma_value_le (l n j a b' : Fin 4) (t : ℝ) :
    ‖NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j (V a b' t)‖≤
      NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*
        (‖valueOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t) := by
  have hγ : NodeIntrinsicCurvatureDerivative.gammaBound (rank := rank) s hBU l n j≤
      NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s :=
    (NodeIntrinsicCriticalSobolev.gammaBound_eq_parent s hBU l n j).trans_le
      (NodeIntrinsicCriticalSobolev.parentGamma_le_total s l n j)
  exact (NodeIntrinsicCurvatureDerivative.norm_gammaMultiply_le s hBU 2 l n j _).trans
    (mul_le_mul hγ (norm_value_le G c i hBU u O d φ hφ hpositive hr a b' t) (norm_nonneg _)
      (NodeIntrinsicCriticalSobolev.gammaTotal_nonneg s))

theorem norm_intrinsic_le (j k n : Fin 4) (t : ℝ) :
    ‖J j k n t‖≤graphCoefficient (rank := rank) G c i (b := b) (r := r)*
      graphNormSum G c i hBU u O d φ hφ hpositive hr t+
      valueCoefficient (rank := rank) (b := b) (r := r) φ*curvatureNormSum G c i hBU u O t := by
  have hcov : ‖GeometricPhysicalIntrinsicFirstTime.covariant G c i hBU u O d φ hφ hpositive hr j k t‖≤
      ‖gradientOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t+
      valueCoefficient (rank := rank) (b := b) (r := r) φ*curvatureNormSum G c i hBU u O t+
      (2*UniformSmoothCoulombBall.rho rank*‖criticalOperator (rank := rank) (b := b) (r := r)‖)*
        graphNormSum G c i hBU u O d φ hφ hpositive hr t :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_gradient_le G c i hBU u O d φ hφ hpositive hr j k t)
        (norm_derivativeTerm_le G c i hBU u O φ j k t)))
      (norm_bracket_le G c i hBU u O d φ hφ hpositive hr j k t))
  have hs (a' : Fin 4) (f : Fin 4 → Pair) :
      ‖∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n a' (V (f l).1 (f l).2 t)‖≤
        4*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s*
          (‖valueOperator (rank := rank) (b := b) (r := r)‖*graphNormSum G c i hBU u O d φ hφ hpositive hr t)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => norm_gamma_value_le G c i hBU u O d φ hφ hpositive hr l n a' (f l).1 (f l).2 t)).trans_eq (by simp))
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_component_le _ n).trans hcov) (hs j (fun l => (l,k)))))
      (hs k (fun l => (j,l))))).trans_eq (by unfold graphCoefficient;ring)

def comparisonConstant : ℝ := ((s).densityUpper*(s).inverseTraceBound^3)*
  (2048*(graphCoefficient (rank := rank) G c i (b := b) (r := r)+valueCoefficient (rank := rank) (b := b) (r := r) φ)^2)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
 theorem comparisonConstant_nonneg : 0≤comparisonConstant (rank := rank) G c i (b := b) (r := r) φ := by
  have hd := (s).densityUpper_pos.le
  have ht := (s).inverseTraceBound_pos.le
  unfold comparisonConstant
  positivity

theorem cutoffFirstEnergy_le_graph {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr t≤
      comparisonConstant (rank := rank) G c i (b := b) (r := r) φ*
        (graphEnergy G c i hBU u O d φ hφ hpositive hr t+curvatureEnergy G c i hBU u O t) := by
  have hG := graphCoefficient_nonneg (rank := rank) G c i (b := b) (r := r)
  have hV := valueCoefficient_nonneg (rank := rank) (b := b) (r := r) φ
  have hH : 0≤graphNormSum G c i hBU u O d φ hφ hpositive hr t := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hK : 0≤curvatureNormSum G c i hBU u O t := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (j k n : Fin 4) : ‖J j k n t‖^2≤
      32*(graphCoefficient (rank := rank) G c i (b := b) (r := r)+valueCoefficient (rank := rank) (b := b) (r := r) φ)^2*
        (graphEnergy G c i hBU u O d φ hφ hpositive hr t+curvatureEnergy G c i hBU u O t) := by
    have hn := norm_intrinsic_le G c i hBU u O d φ hφ hpositive hr j k n t
    have hx : ‖J j k n t‖≤
        (graphCoefficient (rank := rank) G c i (b := b) (r := r)+valueCoefficient (rank := rank) (b := b) (r := r) φ)*
          (graphNormSum G c i hBU u O d φ hφ hpositive hr t+curvatureNormSum G c i hBU u O t) := by
      nlinarith [mul_nonneg hG hK,mul_nonneg hV hH]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hCS := two_sums_sq_le (fun z : Pair => ‖P z.1 z.2 t‖) (fun z : Pair => ‖F z.1 z.2 t‖)
    change (graphNormSum G c i hBU u O d φ hφ hpositive hr t+curvatureNormSum G c i hBU u O t)^2≤
      32*(graphEnergy G c i hBU u O d φ hφ hpositive hr t+curvatureEnergy G c i hBU u O t) at hCS
    rw [mul_pow] at hsq
    calc
      _ ≤ _ := hsq
      _ ≤ (graphCoefficient (rank := rank) G c i (b := b) (r := r)+valueCoefficient (rank := rank) (b := b) (r := r) φ)^2*
          (32*(graphEnergy G c i hBU u O d φ hφ hpositive hr t+curvatureEnergy G c i hBU u O t)) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = _ := by ring
  have hs := sum_three_le (fun n j k => ‖J j k n t‖^2)
    (32*(graphCoefficient (rank := rank) G c i (b := b) (r := r)+valueCoefficient (rank := rank) (b := b) (r := r) φ)^2*
      (graphEnergy G c i hBU u O d φ hφ hpositive hr t+curvatureEnergy G c i hBU u O t))
    (fun n j k => hb j k n)
  have he := (GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy_bounds G c i hBU u O φ hpositive hr t).2
  have hid (j k n : Fin 4) := GeometricPhysicalIntrinsicFirstTime.intrinsic_eq_cutoff G c i hBU u O d φ hφ hpositive hr ht j k n
  simp_rw [←hid] at he
  have hw : 0≤((s).densityUpper*(s).inverseTraceBound^3) :=
    mul_nonneg (s).densityUpper_pos.le (pow_pos (s).inverseTraceBound_pos 3).le
  exact he.trans ((mul_le_mul_of_nonneg_left hs hw).trans_eq (by unfold comparisonConstant;ring))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalFirstEnergyComparison
