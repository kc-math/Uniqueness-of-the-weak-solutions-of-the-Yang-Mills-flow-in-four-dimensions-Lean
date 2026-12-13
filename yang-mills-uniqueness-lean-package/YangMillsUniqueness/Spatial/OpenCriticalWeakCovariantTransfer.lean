import YangMillsUniqueness.Spatial.CriticalWeakCovariantTransfer
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! Genuine critical weak product calculus on arbitrary open finite-volume
regions. Critical values are actual L4 classes, rather than an embedding
assumption for the shape of the region. -/
namespace YangMillsUniqueness.Spatial.OpenCriticalWeakCovariantTransfer
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp Gauge
open WeakCoulombAlignment ThirdSobolevProductDataLp
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ} {U : Set Domain}

theorem weakGradient_mul (hU : IsOpen U)
    (q v : Domain → MatrixFiber rank) (D E : Domain → CoefficientFiber rank)
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hv : MemLp v 2 (domainMeasure U)) (hE : MemLp E 2 (domainMeasure U))
    (hwq : WeakGradient U q D) (hwv : WeakGradient U v E) :
    WeakGradient U (fun x => q x*v x)
      (ThirdSobolevProductWeakCalculus.rawGradient q v D E) := by
  apply WeakGradientOpenLocalization.of_open_neighborhoods
  intro x hx
  obtain ⟨r,hr,hBU⟩ := Metric.isOpen_iff.mp hU x hx
  have hμ : domainMeasure (ball x r)≤domainMeasure U := Measure.restrict_mono hBU le_rfl
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,
    ThirdSobolevProductWeakCalculus.weakGradient_mul hr q v D E
      (hq.mono_measure hμ) (hD.mono_measure hμ) (hv.mono_measure hμ) (hE.mono_measure hμ)
      (WeakGradientOpenLocalization.restrict hwq hBU) (WeakGradientOpenLocalization.restrict hwv hBU)⟩

structure Field (rank : ℕ) (U : Set Domain) where
  value : Lp (MatrixFiber rank) ∞ (domainMeasure U)
  gradient : Lp (CoefficientFiber rank) 4 (domainMeasure U)
  weak_gradient : WeakGradient U value gradient

structure Graph (rank : ℕ) (U : Set Domain) where
  value : Lp (MatrixFiber rank) 2 (domainMeasure U)
  four : Lp (MatrixFiber rank) 4 (domainMeasure U)
  four_ae : four =ᵐ[domainMeasure U] value
  gradient : Lp (CoefficientFiber rank) 2 (domainMeasure U)
  weak_gradient : WeakGradient U value gradient

variable [IsFiniteMeasure (domainMeasure U)]

def component {p : ℝ≥0∞} [Fact (1≤p)] (D : Lp (CoefficientFiber rank) p (domainMeasure U)) (i : Fin 4) :
    Lp (MatrixFiber rank) p (domainMeasure U) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL p (domainMeasure U) D

omit [IsFiniteMeasure (domainMeasure U)] in
theorem component_ae {p : ℝ≥0∞} [Fact (1≤p)] (D : Lp (CoefficientFiber rank) p (domainMeasure U)) (i : Fin 4) :
    component D i =ᵐ[domainMeasure U] fun x => D x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL D

def transpose (S : Field rank U) : Field rank U where
  value := MatrixFiber.transposeL.compLpL ∞ (domainMeasure U) S.value
  gradient := (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 4 (domainMeasure U) S.gradient
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (WeakGradientLinearCalculus.map MatrixFiber.transposeL S.weak_gradient)
    (MatrixFiber.transposeL.coeFn_compLpL S.value).symm
    ((mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL S.gradient).symm

omit [IsFiniteMeasure (domainMeasure U)] in
theorem transpose_value_ae (S : Field rank U) :
    (transpose S).value =ᵐ[domainMeasure U] fun x => MatrixFiber.transpose (S.value x) :=
  MatrixFiber.transposeL.coeFn_compLpL S.value

omit [IsFiniteMeasure (domainMeasure U)] in
theorem transpose_gradient_ae (S : Field rank U) :
    ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,(transpose S).gradient x i=MatrixFiber.transpose (S.gradient x i) := by
  filter_upwards [(mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL S.gradient] with x hx
  intro i
  exact congrArg (fun D : CoefficientFiber rank => D i) hx

def productValue (S T : Field rank U) : Lp (MatrixFiber rank) ∞ (domainMeasure U) :=
  mulLp (domainMeasure U) ∞ ∞ ∞ S.value T.value

def productDerivative (S T : Field rank U) (i : Fin 4) : Lp (MatrixFiber rank) 4 (domainMeasure U) :=
  mulLp (domainMeasure U) 4 ∞ 4 (component S.gradient i) T.value+
    mulLp (domainMeasure U) ∞ 4 4 S.value (component T.gradient i)

def productGradient (S T : Field rank U) : Lp (CoefficientFiber rank) 4 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 4 (productDerivative S T)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem productValue_ae (S T : Field rank U) :
    productValue S T =ᵐ[domainMeasure U] fun x => S.value x*T.value x :=
  mulLp_ae (domainMeasure U) ∞ ∞ ∞ S.value T.value

omit [IsFiniteMeasure (domainMeasure U)] in
theorem productDerivative_ae (S T : Field rank U) (i : Fin 4) :
    productDerivative S T i =ᵐ[domainMeasure U] fun x =>
      S.gradient x i*T.value x+S.value x*T.gradient x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure U) 4 ∞ 4 (component S.gradient i) T.value)
      (mulLp (domainMeasure U) ∞ 4 4 S.value (component T.gradient i)),
    mulLp_ae (domainMeasure U) 4 ∞ 4 (component S.gradient i) T.value,
    mulLp_ae (domainMeasure U) ∞ 4 4 S.value (component T.gradient i),
    component_ae S.gradient i,component_ae T.gradient i] with x ha hl hr hS hT
  exact ha.trans (congrArg₂ (·+·) (hl.trans (congrArg (·*T.value x) hS))
    (hr.trans (congrArg (S.value x*·) hT)))

omit [IsFiniteMeasure (domainMeasure U)] in
theorem productGradient_ae (S T : Field rank U) :
    productGradient S T =ᵐ[domainMeasure U]
      ThirdSobolevProductWeakCalculus.rawGradient S.value T.value S.gradient T.gradient := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 4 (productDerivative S T),
    ae_all_iff.mpr (productDerivative_ae S T)] with x ha hi
  exact ha.trans (PiLp.ext hi)

def product (hU : IsOpen U) (S T : Field rank U) : Field rank U where
  value := productValue S T
  gradient := productGradient S T
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (weakGradient_mul hU _ _ _ _
      ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
      ((Lp.memLp T.value).mono_exponent le_top) ((Lp.memLp T.gradient).mono_exponent (by norm_num))
      S.weak_gradient T.weak_gradient)
    (productValue_ae S T).symm (productGradient_ae S T).symm


def leftValue (S : Field rank U) (F : Graph rank U) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  mulLp (domainMeasure U) ∞ 2 2 S.value F.value

def leftFour (S : Field rank U) (F : Graph rank U) : Lp (MatrixFiber rank) 4 (domainMeasure U) :=
  mulLp (domainMeasure U) ∞ 4 4 S.value F.four

def leftDerivative (S : Field rank U) (F : Graph rank U) (i : Fin 4) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  mulLp (domainMeasure U) 4 4 2 (component S.gradient i) F.four+
    mulLp (domainMeasure U) ∞ 2 2 S.value (component F.gradient i)

def leftGradient (S : Field rank U) (F : Graph rank U) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 (leftDerivative S F)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem leftValue_ae (S : Field rank U) (F : Graph rank U) :
    leftValue S F =ᵐ[domainMeasure U] fun x => S.value x*F.value x :=
  mulLp_ae (domainMeasure U) ∞ 2 2 S.value F.value

omit [IsFiniteMeasure (domainMeasure U)] in
theorem leftFour_ae (S : Field rank U) (F : Graph rank U) :
    leftFour S F =ᵐ[domainMeasure U] leftValue S F := by
  filter_upwards [mulLp_ae (domainMeasure U) ∞ 4 4 S.value F.four,F.four_ae,leftValue_ae S F]
    with x hf he hv
  exact hf.trans ((congrArg (S.value x*·) he).trans hv.symm)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem leftDerivative_ae (S : Field rank U) (F : Graph rank U) (i : Fin 4) :
    leftDerivative S F i =ᵐ[domainMeasure U] fun x =>
      S.gradient x i*F.value x+S.value x*F.gradient x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure U) 4 4 2 (component S.gradient i) F.four)
      (mulLp (domainMeasure U) ∞ 2 2 S.value (component F.gradient i)),
    mulLp_ae (domainMeasure U) 4 4 2 (component S.gradient i) F.four,
    mulLp_ae (domainMeasure U) ∞ 2 2 S.value (component F.gradient i),
    component_ae S.gradient i,component_ae F.gradient i,F.four_ae]
    with x ha hl hr hS hF hf
  exact ha.trans (congrArg₂ (·+·) (hl.trans (congrArg₂ (·*·) hS hf))
    (hr.trans (congrArg (S.value x*·) hF)))

omit [IsFiniteMeasure (domainMeasure U)] in
theorem leftGradient_ae (S : Field rank U) (F : Graph rank U) :
    leftGradient S F =ᵐ[domainMeasure U]
      ThirdSobolevProductWeakCalculus.rawGradient S.value F.value S.gradient F.gradient := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 (leftDerivative S F),
    ae_all_iff.mpr (leftDerivative_ae S F)] with x ha hi
  exact ha.trans (PiLp.ext hi)

def leftProduct (hU : IsOpen U) (S : Field rank U) (F : Graph rank U) : Graph rank U where
  value := leftValue S F
  four := leftFour S F
  four_ae := leftFour_ae S F
  gradient := leftGradient S F
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (weakGradient_mul hU _ _ _ _
      ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
      (Lp.memLp F.value) (Lp.memLp F.gradient) S.weak_gradient F.weak_gradient)
    (leftValue_ae S F).symm (leftGradient_ae S F).symm

def rightValue (F : Graph rank U) (S : Field rank U) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  mulLp (domainMeasure U) 2 ∞ 2 F.value S.value

def rightFour (F : Graph rank U) (S : Field rank U) : Lp (MatrixFiber rank) 4 (domainMeasure U) :=
  mulLp (domainMeasure U) 4 ∞ 4 F.four S.value

def rightDerivative (F : Graph rank U) (S : Field rank U) (i : Fin 4) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  mulLp (domainMeasure U) 2 ∞ 2 (component F.gradient i) S.value+
    mulLp (domainMeasure U) 4 4 2 F.four (component S.gradient i)

def rightGradient (F : Graph rank U) (S : Field rank U) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 (rightDerivative F S)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem rightValue_ae (F : Graph rank U) (S : Field rank U) :
    rightValue F S =ᵐ[domainMeasure U] fun x => F.value x*S.value x :=
  mulLp_ae (domainMeasure U) 2 ∞ 2 F.value S.value

omit [IsFiniteMeasure (domainMeasure U)] in
theorem rightFour_ae (F : Graph rank U) (S : Field rank U) :
    rightFour F S =ᵐ[domainMeasure U] rightValue F S := by
  filter_upwards [mulLp_ae (domainMeasure U) 4 ∞ 4 F.four S.value,F.four_ae,rightValue_ae F S]
    with x hf he hv
  exact hf.trans ((congrArg (·*S.value x) he).trans hv.symm)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem rightDerivative_ae (F : Graph rank U) (S : Field rank U) (i : Fin 4) :
    rightDerivative F S i =ᵐ[domainMeasure U] fun x =>
      F.gradient x i*S.value x+F.value x*S.gradient x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure U) 2 ∞ 2 (component F.gradient i) S.value)
      (mulLp (domainMeasure U) 4 4 2 F.four (component S.gradient i)),
    mulLp_ae (domainMeasure U) 2 ∞ 2 (component F.gradient i) S.value,
    mulLp_ae (domainMeasure U) 4 4 2 F.four (component S.gradient i),
    component_ae F.gradient i,component_ae S.gradient i,F.four_ae]
    with x ha hl hr hF hS hf
  exact ha.trans (congrArg₂ (·+·) (hl.trans (congrArg (·*S.value x) hF))
    (hr.trans (congrArg₂ (·*·) hf hS)))

omit [IsFiniteMeasure (domainMeasure U)] in
theorem rightGradient_ae (F : Graph rank U) (S : Field rank U) :
    rightGradient F S =ᵐ[domainMeasure U]
      ThirdSobolevProductWeakCalculus.rawGradient F.value S.value F.gradient S.gradient := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 (rightDerivative F S),
    ae_all_iff.mpr (rightDerivative_ae F S)] with x ha hi
  exact ha.trans (PiLp.ext hi)

def rightProduct (hU : IsOpen U) (F : Graph rank U) (S : Field rank U) : Graph rank U where
  value := rightValue F S
  four := rightFour F S
  four_ae := rightFour_ae F S
  gradient := rightGradient F S
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (weakGradient_mul hU _ _ _ _ (Lp.memLp F.value) (Lp.memLp F.gradient)
      ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
      F.weak_gradient S.weak_gradient)
    (rightValue_ae F S).symm (rightGradient_ae F S).symm

def conjugate (hU : IsOpen U) (S : Field rank U) (F : Graph rank U) : Graph rank U :=
  rightProduct hU (leftProduct hU (transpose S) F) S

theorem value_ae (hU : IsOpen U) (S : Field rank U) (F : Graph rank U) :
    (conjugate hU S F).value =ᵐ[domainMeasure U] fun x =>
      MatrixFiber.transpose (S.value x)*F.value x*S.value x := by
  filter_upwards [rightValue_ae (leftProduct hU (transpose S) F) S,
    leftValue_ae (transpose S) F,transpose_value_ae S] with x hr hl ht
  exact hr.trans (congrArg (·*S.value x) (hl.trans (congrArg (·*F.value x) ht)))

theorem gradient_ae (hU : IsOpen U) (S : Field rank U) (F : Graph rank U) :
    ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,(conjugate hU S F).gradient x i=
      MatrixFiber.transpose (S.gradient x i)*F.value x*S.value x+
      MatrixFiber.transpose (S.value x)*F.gradient x i*S.value x+
      MatrixFiber.transpose (S.value x)*F.value x*S.gradient x i := by
  filter_upwards [rightGradient_ae (leftProduct hU (transpose S) F) S,
    leftGradient_ae (transpose S) F,leftValue_ae (transpose S) F,
    transpose_value_ae S,transpose_gradient_ae S] with x hr hl hv ht hd
  intro i
  have hr' := congrArg (fun D : CoefficientFiber rank => D i) hr
  have hl' := congrArg (fun D : CoefficientFiber rank => D i) hl
  change (conjugate hU S F).gradient x i=
    (leftProduct hU (transpose S) F).gradient x i*S.value x+
      (leftProduct hU (transpose S) F).value x*S.gradient x i at hr'
  change (leftProduct hU (transpose S) F).gradient x i=
    (transpose S).gradient x i*F.value x+(transpose S).value x*F.gradient x i at hl'
  change (leftProduct hU (transpose S) F).value x=(transpose S).value x*F.value x at hv
  rw [hr',hl',hv,ht,hd i]
  noncomm_ring


def valueTwo (S : Field rank U) : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  FiniteMeasureTop.lower (domainMeasure U) 2 S.value

theorem valueTwo_ae (S : Field rank U) : valueTwo S =ᵐ[domainMeasure U] S.value :=
  FiniteMeasureTop.lower_ae (domainMeasure U) 2 S.value

theorem orthogonalTwo (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1) :
    ∀ᵐ x ∂domainMeasure U,valueTwo S x*MatrixFiber.transpose (valueTwo S x)=1 := by
  filter_upwards [valueTwo_ae S,hS] with x hv hs
  rwa [hv]

theorem transpose_derivative (hU : IsOpen U) (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1) :
    ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,MatrixFiber.transpose (S.gradient x i)=
      -(MatrixFiber.transpose (S.value x)*S.gradient x i*MatrixFiber.transpose (S.value x)) := by
  let P := product hU (transpose S) S
  let q := valueTwo P
  let D := FiniteMeasureLp.fourToTwo (domainMeasure U) P.gradient
  have hqw : WeakGradient U q D := SmoothWeakGradient.weakGradient_congr P.weak_gradient
    (valueTwo_ae P).symm (FiniteMeasureLp.fourToTwo_ae (domainMeasure U) P.gradient).symm
  have hq : q =ᵐ[domainMeasure U] fun _ => (1 : MatrixFiber rank) := by
    filter_upwards [valueTwo_ae P,productValue_ae (transpose S) S,transpose_value_ae S,hS]
      with x hv hp ht ho
    change P.value x=(transpose S).value x*S.value x at hp
    exact hv.trans (hp.trans ((congrArg (·*S.value x) ht).trans
      (GaugeGradientBound.transpose_orthogonal (S.value x) ho)))
  have hwconst : WeakGradient U q (0 : Lp (CoefficientFiber rank) 2 (domainMeasure U)) := by
    apply SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient
        (f := fun _ : Domain => (1 : MatrixFiber rank)) contDiff_const U) hq.symm
    filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure U)] with x hx
    rw [hx]
    ext i
    simp only [SmoothWeakGradient.coordinateGradient_apply,fderiv_const_apply,
      zero_apply,PiLp.zero_apply,Pi.zero_apply]
  have hD : D=0 := LocalWeakGradientUniqueness.weakGradient_unique hU q D 0 hqw hwconst
  filter_upwards [FiniteMeasureLp.fourToTwo_ae (domainMeasure U) P.gradient,
    productGradient_ae (transpose S) S,transpose_value_ae S,transpose_gradient_ae S,
    Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure U),hS] with x hd hp ht hDt hz ho
  intro i
  have he := congrArg (fun E : CoefficientFiber rank => E i) hp
  change P.gradient x i=(transpose S).gradient x i*S.value x+(transpose S).value x*S.gradient x i at he
  have heD := congrArg (fun E : CoefficientFiber rank => E i) hd
  change D x i=P.gradient x i at heD
  rw [hD,hz] at heD
  change (0 : MatrixFiber rank)=P.gradient x i at heD
  have hzero : MatrixFiber.transpose (S.gradient x i)*S.value x+
      MatrixFiber.transpose (S.value x)*S.gradient x i=0 := by
    rw [←hDt i,←ht,←he,←heD]
  have htan : MatrixFiber.transpose (MatrixFiber.transpose (S.value x)*S.gradient x i)=
      -(MatrixFiber.transpose (S.value x)*S.gradient x i) := by
    rw [MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left hzero
  exact WeakMaurerCartan.transpose_direction_eq (S.value x) (S.gradient x i) ho htan

def covariant (A : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (F : Graph rank U) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  F.gradient+WeakNeumannSolver.bracketL (domainMeasure U) A F.four

omit [IsFiniteMeasure (domainMeasure U)] in
theorem covariant_ae (A : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (F : Graph rank U) :
    ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,covariant A F x i=F.gradient x i+⁅A x i,F.value x⁆ := by
  filter_upwards [Lp.coeFn_add F.gradient (WeakNeumannSolver.bracketL (domainMeasure U) A F.four),
    WeakNeumannSolver.bracketL_ae (domainMeasure U) A F.four,F.four_ae] with x ha hb hf
  intro i
  change covariant A F x=_ at ha
  rw [ha]
  change F.gradient x i+WeakNeumannSolver.bracketL (domainMeasure U) A F.four x i=_
  rw [hb,hf]
  rfl

theorem covariant_eq (hU : IsOpen U) (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hAffine : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,S.gradient x i=S.value x*a x i-A x i*S.value x)
    (F : Graph rank U) :
    covariant a (conjugate hU S F)=
      FixedOrthogonalConjugation.coefficient (valueTwo S) (orthogonalTwo S hS) (covariant A F) := by
  apply Lp.ext
  filter_upwards [covariant_ae a (conjugate hU S F),covariant_ae A F,
    value_ae hU S F,gradient_ae hU S F,transpose_derivative hU S hS,hAffine,hS,
    FixedOrthogonalConjugation.coefficient_ae (valueTwo S) (orthogonalTwo S hS) (covariant A F),
    valueTwo_ae S] with x hc hC hv hd ht he ho hQ hS2
  apply PiLp.ext
  intro i
  have hleft : MatrixFiber.transpose (S.value x)*S.value x=1 :=
    GaugeGradientBound.transpose_orthogonal (S.value x) ho
  have ha : MatrixFiber.transpose (S.value x)*A x i*S.value x+
      MatrixFiber.transpose (S.value x)*S.gradient x i=a x i := by
    rw [he i]
    calc
      _ = (MatrixFiber.transpose (S.value x)*S.value x)*a x i := by noncomm_ring
      _ = _ := by rw [hleft,one_mul]
  have halgebra :
      (MatrixFiber.transpose (S.gradient x i)*F.value x*S.value x+
        MatrixFiber.transpose (S.value x)*F.gradient x i*S.value x+
        MatrixFiber.transpose (S.value x)*F.value x*S.gradient x i)+
        ⁅a x i,MatrixFiber.transpose (S.value x)*F.value x*S.value x⁆=
      MatrixFiber.transpose (S.value x)*(F.gradient x i+⁅A x i,F.value x⁆)*S.value x := by
    rw [ht i]
    simpa only [ha] using CoordinateGauge.Algebra.covariant_derivative (S.value x)
      (MatrixFiber.transpose (S.value x)) (A x i) (S.gradient x i) (F.value x) (F.gradient x i) ho
  have hright : FixedOrthogonalConjugation.coefficient (valueTwo S) (orthogonalTwo S hS)
      (covariant A F) x i=MatrixFiber.transpose (S.value x)*(F.gradient x i+⁅A x i,F.value x⁆)*S.value x := by
    calc
      _ = GaugeForcing.action (valueTwo S x) (valueTwo S x) (covariant A F x) i :=
        congrArg (fun Q : CoefficientFiber rank => Q i) hQ
      _ = MatrixFiber.transpose (valueTwo S x)*covariant A F x i*valueTwo S x := rfl
      _ = _ := congrArg₂ (fun M N : MatrixFiber rank => MatrixFiber.transpose M*N*M) hS2 (hC i)
  calc
    _ = (conjugate hU S F).gradient x i+⁅a x i,(conjugate hU S F).value x⁆ := hc i
    _ = _ := (congrArg₂ (·+·) (hd i) (congrArg (fun Q : MatrixFiber rank => ⁅a x i,Q⁆) hv)).trans
      (halgebra.trans hright.symm)

theorem norm_covariant (hU : IsOpen U) (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hAffine : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,S.gradient x i=S.value x*a x i-A x i*S.value x)
    (F : Graph rank U) : ‖covariant a (conjugate hU S F)‖=‖covariant A F‖ := by
  rw [covariant_eq hU S hS A a hAffine F,FixedOrthogonalConjugation.norm_coefficient]

theorem gradient_eq_of_value (hU : IsOpen U) (F H : Graph rank U) (hv : F.value=H.value) :
    F.gradient=H.gradient := by
  have hH : WeakGradient U F.value H.gradient := by rw [hv];exact H.weak_gradient
  exact LocalWeakGradientUniqueness.weakGradient_unique hU F.value F.gradient H.gradient F.weak_gradient hH


omit [IsFiniteMeasure (domainMeasure U)] in
theorem bounded_memLp (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1) :
    MemLp q ∞ (domainMeasure U) := by
  apply memLp_top_of_bound (Lp.aestronglyMeasurable q) ‖(1 : MatrixFiber rank)‖
  exact hq.mono fun _ hx => (OrthogonalTarget.norm_eq_norm_one hx).le

def boundedValue (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1) :
    Lp (MatrixFiber rank) ∞ (domainMeasure U) := (bounded_memLp q hq).toLp q

omit [IsFiniteMeasure (domainMeasure U)] in
theorem boundedValue_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1) :
    boundedValue q hq =ᵐ[domainMeasure U] q := MemLp.coeFn_toLp _

def equationGradient (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) : Lp (CoefficientFiber rank) 4 (domainMeasure U) :=
  OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable q) hq A a

omit [IsFiniteMeasure (domainMeasure U)] in
theorem equationGradient_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,equationGradient q hq A a x i=q x*a x i-A x i*q x :=
  OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable q) hq A a

def ofEquation (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (he : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,D x i=q x*a x i-A x i*q x) : Field rank U where
  value := boundedValue q hq
  gradient := equationGradient q hq A a
  weak_gradient := by
    apply SmoothWeakGradient.weakGradient_congr hw (boundedValue_ae q hq).symm
    filter_upwards [equationGradient_ae q hq A a,he] with x hd hD
    exact PiLp.ext (fun i => (hD i).trans (hd i).symm)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem ofEquation_gradient_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (he : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,D x i=q x*a x i-A x i*q x) :
    (ofEquation q hq D hw A a he).gradient =ᵐ[domainMeasure U] D := by
  filter_upwards [equationGradient_ae q hq A a,he] with x hd hD
  exact PiLp.ext (fun i => (hd i).trans (hD i).symm)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem norm_ofEquation_gradient_le (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,q x*MatrixFiber.transpose (q x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (he : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,D x i=q x*a x i-A x i*q x) :
    ‖(ofEquation q hq D hw A a he).gradient‖≤‖a‖+‖A‖ :=
  OrthogonalLpAction.norm_firstOrder_le (Lp.aestronglyMeasurable q) hq A a

theorem covariant_congr (hU : IsOpen U) (A : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (F H : Graph rank U) (hv : F.value=H.value) : covariant A F=covariant A H := by
  have hD := gradient_eq_of_value hU F H hv
  have h4 : F.four=H.four := by
    apply Lp.ext
    filter_upwards [F.four_ae,H.four_ae] with x hf hh
    rw [hf,hh,hv]
  unfold covariant
  rw [hD,h4]

theorem covariant_eq_of_value_ae (hU : IsOpen U) (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hAffine : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,S.gradient x i=S.value x*a x i-A x i*S.value x)
    (F H : Graph rank U)
    (hv : H.value =ᵐ[domainMeasure U] fun x => MatrixFiber.transpose (S.value x)*F.value x*S.value x) :
    covariant a H=FixedOrthogonalConjugation.coefficient (valueTwo S) (orthogonalTwo S hS) (covariant A F) := by
  have hval : H.value=(conjugate hU S F).value := Lp.ext (hv.trans (value_ae hU S F).symm)
  exact (covariant_congr hU a H (conjugate hU S F) hval).trans (covariant_eq hU S hS A a hAffine F)

theorem norm_covariant_of_value_ae (hU : IsOpen U) (S : Field rank U)
    (hS : ∀ᵐ x ∂domainMeasure U,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hAffine : ∀ᵐ x ∂domainMeasure U,∀ i : Fin 4,S.gradient x i=S.value x*a x i-A x i*S.value x)
    (F H : Graph rank U)
    (hv : H.value =ᵐ[domainMeasure U] fun x => MatrixFiber.transpose (S.value x)*F.value x*S.value x) :
    ‖covariant a H‖=‖covariant A F‖ := by
  rw [covariant_eq_of_value_ae hU S hS A a hAffine F H hv,FixedOrthogonalConjugation.norm_coefficient]

end
end YangMillsUniqueness.Spatial.OpenCriticalWeakCovariantTransfer
