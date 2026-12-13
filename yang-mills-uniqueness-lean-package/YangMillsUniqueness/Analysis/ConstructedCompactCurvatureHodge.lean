import YangMillsUniqueness.Spatial.CompactTwoFormHodge
import YangMillsUniqueness.Spatial.TwoFormCriticalHodge
import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureBianchi

/-! Sharp localized Hodge and critical Sobolev bounds for the SAME
constructed temporal curvature and its actual weak spatial gradients.
The full cutoff exterior derivative contains the actual Bianchi
commutators and differentiated-cutoff terms. No time gradient bound is
inferred from these pointwise spatial identities. -/

namespace YangMillsUniqueness.ConstructedCompactCurvatureHodge
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature TwoFormHodgeAlgebra GlobalWeakGradientLimit
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)

def values (t : ℝ) : CompactTwoFormHodge.Values rank (ball b r) := fun i j =>
  ConstructedCurvatureGradientFields.value O i j t

def gradients (t : ℝ) : CompactTwoFormHodge.Gradients rank (ball b r) := fun i j =>
  ConstructedCurvatureGradientFields.gradient O hpositive hr i j t

theorem values_skew (t : ℝ) (i j : Fin 4) : values O t i j=-(values O t j i) := by
  by_cases ht : t∈Ioc 0 T
  · apply Lp.ext
    filter_upwards [ConstructedPositiveCurvatureRegularity.component_ae O i j t,
      ConstructedPositiveCurvatureRegularity.component_ae O j i t,ConstructedCurvatureLieFields.curvature_skew O t,
      Lp.coeFn_neg (values O t j i)] with x hi hj hs hn
    rw [hn]
    change values O t i j x=-(values O t j i x)
    dsimp only [values]
    rw [ConstructedCurvatureGradientFields.value_at O ht,ConstructedCurvatureGradientFields.value_at O ht,hi,hj]
    exact hs i j
  · simp only [values,ConstructedCurvatureGradientFields.value_zero O ht,neg_zero]

theorem ordinary_cyclic (t : ℝ) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    gradients O hpositive hr t i j x k+gradients O hpositive hr t j k x i+gradients O hpositive hr t k i x j=
      -(WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t i j x) k+
        WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t j k x) i+
        WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t k i x) j) := by
  have he (a b : Fin 4) : ConstructedCurvatureGradientFields.covariant O hpositive hr a b t =ᵐ[μ] fun x =>
      gradients O hpositive hr t a b x+WeakNeumannSolver.coefficientBracket
        ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t a b x) := by
    filter_upwards [Lp.coeFn_add (gradients O hpositive hr t a b)
        (WeakNeumannSolver.bracketL μ (O.node (projIcc 0 T hT.le t)).connection.four
          (ConstructedCurvatureGradientFields.critical O hpositive hr a b t)),
      WeakNeumannSolver.bracketL_ae μ (O.node (projIcc 0 T hT.le t)).connection.four
        (ConstructedCurvatureGradientFields.critical O hpositive hr a b t),
      ConstructedCurvatureGradientFields.critical_ae O hpositive hr a b t] with x hc hb hf
    change ConstructedCurvatureGradientFields.covariant O hpositive hr a b t x=_ at hc
    rw [hc]
    change gradients O hpositive hr t a b x+WeakNeumannSolver.bracketL μ
      (O.node (projIcc 0 T hT.le t)).connection.four (ConstructedCurvatureGradientFields.critical O hpositive hr a b t) x=_
    rw [hb,hf]
    rfl
  filter_upwards [ConstructedCovariantCurvatureBianchi.cyclic O hpositive hr t i j k,
    he i j,he j k,he k i] with x hc h₁ h₂ h₃
  rw [h₁,h₂,h₃] at hc
  simp only [PiLp.add_apply] at hc
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (gradients O hpositive hr t j k x i+WeakNeumannSolver.coefficientBracket
        ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t j k x) i)+
      (gradients O hpositive hr t k i x j+WeakNeumannSolver.coefficientBracket
        ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t k i x) j)+
      (gradients O hpositive hr t i j x k+WeakNeumannSolver.coefficientBracket
        ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t i j x) k) := by abel
    _ = 0 := hc

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ⊆ball b r) (hχbound : ∀ x∈ball b r,‖χ x‖≤1)
    {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈ball b r,‖WeakCutoff.scalarGradient χ x‖≤L)

def cutoffValue (t : ℝ) : GlobalH1TwoFormHodge.Values rank :=
  CompactTwoFormHodge.value measurableSet_ball hχ hχU hχbound (values O t)

def cutoffGradient (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  CompactTwoFormHodge.gradient measurableSet_ball hχ hχU hχbound hL hdχ (values O t) (gradients O hpositive hr t)

include hsχ in
theorem cutoff_weak (t : ℝ) (i j : Fin 4) : WeakGradient univ (cutoffValue O hχ hχU hχbound t i j)
    (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t i j) :=
  CompactTwoFormHodge.weak measurableSet_ball hχ hχU hχbound hL hdχ hsχ _ _
    (fun a b => ConstructedCurvatureGradientFields.gradient_weak O hpositive hr a b t) i j

theorem cutoff_skew (t : ℝ) (i j : Fin 4) :
    cutoffValue O hχ hχU hχbound t i j=-(cutoffValue O hχ hχU hχbound t j i) :=
  CompactTwoFormHodge.value_skew measurableSet_ball hχ hχU hχbound _ (values_skew O t) i j

include hsχ in
theorem hodge_eq (t : ℝ) :
    gradientEnergy (GlobalH1TwoFormHodge.derivative (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t))=
      (1/3 : ℝ)*cyclicEnergy (GlobalH1TwoFormHodge.derivative (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t))+
      2*GlobalH1TwoFormHodge.divergenceEnergy (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t) :=
  GlobalH1TwoFormHodge.energy_eq (cutoffValue O hχ hχU hχbound t)
    (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t)
    (cutoff_weak O hpositive hr hχ hsχ hχU hχbound hL hdχ t) (cutoff_skew O hχ hχU hχbound t)

def cutoffCritical (t : ℝ) (i j : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  TwoFormCriticalHodge.four (cutoffValue O hχ hχU hχbound t)
    (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t)
    (cutoff_weak O hpositive hr hχ hsχ hχU hχbound hL hdχ t) i j

theorem cutoffCritical_ae (t : ℝ) (i j : Fin 4) :
    cutoffCritical O hpositive hr hχ hsχ hχU hχbound hL hdχ t i j =ᵐ[volume]
      fun x => χ x • values O t i j x :=
  (TwoFormCriticalHodge.four_ae _ _ _ i j).trans (CompactTwoFormHodge.value_ae measurableSet_ball hχ hχU hχbound _ i j)

theorem criticalEnergy_le (t : ℝ) :
    (∑ i : Fin 4,∑ j : Fin 4,‖cutoffCritical O hpositive hr hχ hsχ hχU hχbound hL hdχ t i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        ((1/3 : ℝ)*cyclicEnergy (GlobalH1TwoFormHodge.derivative
          (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t))+
          2*GlobalH1TwoFormHodge.divergenceEnergy (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t)) :=
  TwoFormCriticalHodge.criticalEnergy_le _ _ (cutoff_weak O hpositive hr hχ hsχ hχU hχbound hL hdχ t)
    (cutoff_skew O hχ hχU hχbound t)

theorem cutoff_bianchi_ae (t : ℝ) (i j k : Fin 4) :
    (projection k (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t i j)+
      projection i (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t j k)+
      projection j (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t k i) :
        Lp (MatrixFiber rank) 2 (volume : Measure Domain)) =ᵐ[volume]
    fun x => χ x • (-(WeakNeumannSolver.coefficientBracket
        ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t i j x) k+
      WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t j k x) i+
      WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.four x) (values O t k i x) j))+
      (testDerivative χ x k • values O t i j x+testDerivative χ x i • values O t j k x+testDerivative χ x j • values O t k i x) := by
  have hc := (ae_restrict_iff' measurableSet_ball).mp (ordinary_cyclic O hpositive hr t i j k)
  filter_upwards [CompactTwoFormHodge.cyclic_ae measurableSet_ball hχ hχU hχbound hL hdχ
    (values O t) (gradients O hpositive hr t) i j k,hc] with x he hc
  change (projection k (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t i j)+
    projection i (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t j k)+
    projection j (cutoffGradient O hpositive hr hχ hχU hχbound hL hdχ t k i)) x=_ at he
  rw [he]
  by_cases hx : x∈ball b r
  · rw [hc hx]
  · have hz : χ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht))
    rw [hz,zero_smul,zero_smul]

end
end YangMillsUniqueness.ConstructedCompactCurvatureHodge
