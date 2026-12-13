import YangMillsUniqueness.Spatial.NonlinearCoulombWeakConstraint
import YangMillsUniqueness.Spatial.LieNeumannSpaces
import YangMillsUniqueness.Spatial.WeakDivergenceSubspace

/-!
# A complete graph of actual Neumann coefficient perturbations

The coefficient is an actual L4 one-form and its divergence is an actual
L3 matrix field. Every full H1 test imposes the weak Neumann identity.
These bounded test functionals define a closed linear graph. Constant
tests prove source compatibility. Compact smooth tests recover the actual
distributional divergence. In the closed Lie-valued graph, only the
coefficient is constrained: divergence membership in the same Lie algebra
is a theorem, not an additional parameter condition.
-/

namespace YangMillsUniqueness.Spatial.NeumannPerturbationGraph
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

abbrev Coefficient (rank : ℕ) (r : ℝ) :=
  Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r))
abbrev Source (rank : ℕ) (r : ℝ) := ThirdNeumannOperator.ForcingValue rank r
abbrev Ambient (rank : ℕ) (r : ℝ) := Coefficient rank r × Source rank r

def testFunctional (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    Ambient rank r →L[ℝ] ℝ where
  toFun p :=
    inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) p.1)
      (SobolevTraceLinear.graphGradient w) +
    inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) p.2)
      (SobolevTraceLinear.graphValue w)
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,map_add,inner_add_left]; ring
  map_smul' s p := by
    change inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (s • p.1))
      (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (s • p.2))
        (SobolevTraceLinear.graphValue w) = _
    simp only [map_smul,real_inner_smul_left,smul_eq_mul,RingHom.id_apply]
    ring
  cont := by fun_prop

theorem testFunctional_apply (w : SobolevTraceLinear.Space rank (0 : Domain) r)
    (p : Ambient rank r) :
    testFunctional w p =
      inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) p.1)
        (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) p.2)
        (SobolevTraceLinear.graphValue w) := rfl

def graph : Submodule ℝ (Ambient rank r) :=
  ⨅ w : SobolevTraceLinear.Space rank (0 : Domain) r, LinearMap.ker (testFunctional w).toLinearMap

theorem mem_graph_iff (p : Ambient rank r) : p ∈ graph ↔
    ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) p.1)
        (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) p.2)
        (SobolevTraceLinear.graphValue w) := by
  simp only [graph,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,testFunctional_apply]
  exact forall_congr' fun _ => add_eq_zero_iff_eq_neg

theorem graph_isClosed : IsClosed (graph (rank := rank) (r := r) : Set (Ambient rank r)) := by
  simpa only [graph,Submodule.coe_iInf] using
    (isClosed_iInter fun w : SobolevTraceLinear.Space rank (0 : Domain) r =>
      ContinuousLinearMap.isClosed_ker (testFunctional w))

abbrev Space (rank : ℕ) (_hr : 0 < r) := graph (rank := rank) (r := r)

instance completeSpace (hr : 0 < r) : CompleteSpace (Space rank hr) :=
  (graph_isClosed (rank := rank) (r := r)).completeSpace_coe

def coefficient (hr : 0 < r) : Space rank hr →L[ℝ] Coefficient rank r :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph (rank := rank) (r := r)).subtypeL

def source (hr : 0 < r) : Space rank hr →L[ℝ] Source rank r :=
  (ContinuousLinearMap.snd ℝ _ _).comp (graph (rank := rank) (r := r)).subtypeL

theorem coefficient_apply (hr : 0 < r) (p : Space rank hr) : coefficient hr p = p.val.1 := rfl
theorem source_apply (hr : 0 < r) (p : Space rank hr) : source hr p = p.val.2 := rfl

theorem norm_coefficient_le (hr : 0 < r) (p : Space rank hr) : ‖coefficient hr p‖ ≤ ‖p‖ :=
  norm_fst_le p.val

theorem norm_source_le (hr : 0 < r) (p : Space rank hr) : ‖source hr p‖ ≤ ‖p‖ :=
  norm_snd_le p.val

def ofPair (hr : 0 < r) (b : Coefficient rank r) (g : Source rank r)
    (h : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) b)
        (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) g)
        (SobolevTraceLinear.graphValue w)) : Space rank hr :=
  ⟨(b,g),(mem_graph_iff (b,g)).mpr h⟩

@[simp] theorem coefficient_ofPair (hr : 0 < r) (b : Coefficient rank r) (g : Source rank r) (h) :
    coefficient hr (ofPair hr b g h) = b := rfl

@[simp] theorem source_ofPair (hr : 0 < r) (b : Coefficient rank r) (g : Source rank r) (h) :
    source hr (ofPair hr b g h) = g := rfl

theorem variational (hr : 0 < r) (p : Space rank hr)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (coefficient hr p))
      (SobolevTraceLinear.graphGradient w) =
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source hr p))
      (SobolevTraceLinear.graphValue w) :=
  (mem_graph_iff p.val).mp p.property w

theorem source_integralL_zero (hr : 0 < r) (p : Space rank hr) :
    ThirdNeumannOperator.integralL (source hr p) = 0 := by
  have hz (v : MatrixFiber rank) : inner ℝ (ThirdNeumannOperator.integralL (source hr p)) v = 0 := by
    have hv := variational hr p (SobolevMeanDecomposition.constant v)
    rw [SobolevMeanDecomposition.graphGradient_constant,inner_zero_right,
      SobolevMeanDecomposition.graphValue_constant,NeumannBoundaryData.inner_const] at hv
    change 0 = -inner ℝ (ThirdNeumannOperator.integralL (source hr p)) v at hv
    linarith
  exact inner_self_eq_zero.mp (hz _)

theorem source_mean_zero (hr : 0 < r) (p : Space rank hr) :
    (∫ x, source hr p x ∂domainMeasure (ball (0 : Domain) r)) = 0 :=
  (ThirdNeumannOperator.integralL_apply _).symm.trans (source_integralL_zero hr p)

def compatibleSource (hr : 0 < r) : Space rank hr →L[ℝ] ThirdNeumannOperator.Forcing rank r :=
  (source hr).codRestrict ThirdNeumannOperator.compatibleForcing (source_integralL_zero hr)

@[simp] theorem compatibleSource_val (hr : 0 < r) (p : Space rank hr) :
    (compatibleSource hr p).val = source hr p := rfl

theorem weakDivergence_lower (hr : 0 < r) (p : Space rank hr) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r)
      (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (coefficient hr p))
      (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source hr p)) :=
  NonlinearCoulombWeakConstraint.hasDivergence_of_pairing _ _ (variational hr p)

theorem weakDivergence (hr : 0 < r) (p : Space rank hr) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r) (coefficient hr p) (source hr p) :=
  WeakDivergence.congr_ae (weakDivergence_lower hr p)
    (FiniteMeasureLp.fourToTwo_ae _ _) (FiniteMeasureThree.lower_ae _ _)

def coefficientProjection (G : ClosedMatrixGroup rank) : Coefficient rank r →L[ℝ] Coefficient rank r :=
  (mapCoefficientsCLM G.lie.starProjection).compLpL 4 (domainMeasure (ball (0 : Domain) r))

theorem coefficientProjection_ae (G : ClosedMatrixGroup rank) (b : Coefficient rank r) :
    coefficientProjection G b =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => mapCoefficients G.lie.starProjection (b x) :=
  (mapCoefficientsCLM G.lie.starProjection).coeFn_compLpL b

theorem coefficientProjection_eq_self_iff (G : ClosedMatrixGroup rank) (b : Coefficient rank r) :
    coefficientProjection G b = b ↔
      ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, b x i ∈ G.lie := by
  constructor
  · intro he
    filter_upwards [coefficientProjection_ae G b] with x hx
    rw [he] at hx
    intro i
    exact G.lie.starProjection_eq_self_iff.mp
      (congrArg (fun D : CoefficientFiber rank => D i) hx).symm
  · intro hb
    apply Lp.ext
    filter_upwards [coefficientProjection_ae G b,hb] with x hx hmem
    apply hx.trans
    apply PiLp.ext
    intro i
    exact G.lie.starProjection_eq_self_iff.mpr (hmem i)

def lieGraph (G : ClosedMatrixGroup rank) (hr : 0 < r) : Submodule ℝ (Space rank hr) :=
  LinearMap.ker ((coefficientProjection G-ContinuousLinearMap.id ℝ (Coefficient rank r)).comp (coefficient hr)).toLinearMap

theorem lieGraph_isClosed (G : ClosedMatrixGroup rank) (hr : 0 < r) :
    IsClosed (lieGraph G hr : Set (Space rank hr)) :=
  ContinuousLinearMap.isClosed_ker _

abbrev LieSpace (G : ClosedMatrixGroup rank) (hr : 0 < r) := lieGraph G hr

instance lie_completeSpace (G : ClosedMatrixGroup rank) (hr : 0 < r) : CompleteSpace (LieSpace G hr) :=
  (lieGraph_isClosed G hr).completeSpace_coe

theorem mem_lieGraph_iff (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : Space rank hr) :
    p ∈ lieGraph G hr ↔
      ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, coefficient hr p x i ∈ G.lie := by
  change coefficientProjection G (coefficient hr p)-coefficient hr p=0 ↔ _
  rw [sub_eq_zero]
  exact coefficientProjection_eq_self_iff G (coefficient hr p)

def lieInclusion (G : ClosedMatrixGroup rank) (hr : 0 < r) : LieSpace G hr →L[ℝ] Space rank hr :=
  (lieGraph G hr).subtypeL

def lieCoefficient (G : ClosedMatrixGroup rank) (hr : 0 < r) : LieSpace G hr →L[ℝ] Coefficient rank r :=
  (coefficient hr).comp (lieInclusion G hr)

theorem coefficient_mem (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, lieCoefficient G hr p x i ∈ G.lie :=
  (mem_lieGraph_iff G hr p.val).mp p.property

/-- Source Lie membership follows from the actual weak divergence. -/
theorem source_mem (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), source hr p.val x ∈ G.lie := by
  have hd := WeakDivergence.congr_ae (weakDivergence hr p.val)
    (EventuallyEq.refl _ _)
    (FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (source hr p.val)).symm
  have hm := WeakDivergenceSubspace.source_mem isOpen_ball G.lie
    (coefficient hr p.val)
    (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source hr p.val))
    hd (coefficient_mem G hr p)
  filter_upwards [hm,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
    (source hr p.val)] with x hx he
  rw [← he]
  exact hx

def lieSource (G : ClosedMatrixGroup rank) (hr : 0 < r) :
    LieSpace G hr →L[ℝ] LieNeumannSpaces.LieY G r :=
  ((compatibleSource hr).comp (lieInclusion G hr)).codRestrict (LieNeumannSpaces.lieForcing G)
    (fun p => (LieNeumannSpaces.mem_lieForcing_iff G _).mpr (source_mem G hr p))

@[simp] theorem lieSource_val (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : LieSpace G hr) :
    (lieSource G hr p).val = compatibleSource hr p.val := rfl

@[simp] theorem lieSource_value (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : LieSpace G hr) :
    (lieSource G hr p).val.val = source hr p.val := rfl

end
end YangMillsUniqueness.Spatial.NeumannPerturbationGraph
