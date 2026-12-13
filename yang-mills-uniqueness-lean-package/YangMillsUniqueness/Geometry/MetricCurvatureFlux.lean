import YangMillsUniqueness.Geometry.MetricCurvatureFluxCoefficients

/-! Actual L2 metric two-form flux and its coordinate covariant
divergence. Both inverse-metric weights and their derivatives are kept.
The flux has the genuine weak covariant derivative obtained from the
scalar product rule. This module does not identify a flow's forcing. -/

namespace YangMillsUniqueness.Geometry.MetricCurvatureFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricCurvatureFluxCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
local notation "μ" => domainMeasure s.U
abbrev Pair := Fin 4×Fin 4
abbrev Values := Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 μ
abbrev Derivatives := Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 μ

def flux (F : Values (rank := rank) s) (j l : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  ∑ z : Pair,multiply s z.1 z.2 j l (F z.1 z.2)

def fluxGradient (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (j l : Fin 4) :
    Lp (CoefficientFiber rank) 2 μ :=
  ∑ z : Pair,CompactScalarGradient.gradient s.window (coefficient p z.1 z.2 j l)
    (smooth p z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2)

def term (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (j l : Fin 4) (z : Pair) :
    Lp (MatrixFiber rank) 2 μ :=
  multiplyDerivative s z.1 z.2 j l j (F z.1 z.2)+
    multiply s z.1 z.2 j l (CompactScalarGradient.project s.window j (C z.1 z.2))

def divergenceComponent (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (l : Fin 4) :
    Lp (MatrixFiber rank) 2 μ := ∑ j : Fin 4,∑ z : Pair,term s F C j l z

def divergence (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) :
    Lp (CoefficientFiber rank) 2 μ := HilbertArrayLp.assemble μ 2 (divergenceComponent s F C)

theorem flux_ae (F : Values (rank := rank) s) (j l : Fin 4) :
    flux s F j l =ᵐ[μ] fun x => ∑ z : Pair,coefficient p z.1 z.2 j l x • F z.1 z.2 x := by
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun z : Pair => multiply s z.1 z.2 j l (F z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => multiply_ae s z.1 z.2 j l (F z.1 z.2))] with x hs hm
  change flux s F j l x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun z _ => hm z)

theorem fluxGradient_ae (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (j l : Fin 4) :
    ∀ᵐ x ∂μ,∀ m,fluxGradient s F C j l x m=∑ z : Pair,
      (derivative p z.1 z.2 j l m x • F z.1 z.2 x+coefficient p z.1 z.2 j l x • C z.1 z.2 x m) := by
  let D := fun z : Pair => CompactScalarGradient.gradient s.window (coefficient p z.1 z.2 j l)
    (smooth p z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2)
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ D,
    ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.gradient_ae s.window (coefficient p z.1 z.2 j l)
      (smooth p z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2))] with x hs hd
  intro m
  change fluxGradient s F C j l x=_ at hs
  rw [hs]
  have hp : (∑ z : Pair,D z x) m=∑ z : Pair,D z x m :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) m) (fun z => D z x) Finset.univ
  rw [hp]
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun v : CoefficientFiber rank => v m) (hd z))

theorem project_fluxGradient (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (j l m : Fin 4) :
    CompactScalarGradient.project s.window m (fluxGradient s F C j l)=
      ∑ z : Pair,(multiplyDerivative s z.1 z.2 j l m (F z.1 z.2)+
        multiply s z.1 z.2 j l (CompactScalarGradient.project s.window m (C z.1 z.2))) := by
  rw [fluxGradient,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact HilbertArrayLp.project_assemble μ 2 _ m

theorem divergenceComponent_eq (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (l : Fin 4) :
    divergenceComponent s F C l=∑ j : Fin 4,CompactScalarGradient.project s.window j (fluxGradient s F C j l) := by
  simp only [divergenceComponent,project_fluxGradient,term]

theorem flux_has_covariantGradient (a : Domain → CoefficientFiber rank)
    (F : Values (rank := rank) s) (D C : Derivatives (rank := rank) s)
    (hw : ∀ i k,WeakGradient s.U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[μ] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (j l : Fin 4) : Gauge.WeakCovariantGauge.HasCovariantGradient s.U a (flux s F j l) (fluxGradient s F C j l) :=
  CompactScalarGradient.sum_covariant s.window (Finset.univ : Finset Pair) a _ _ (fun z _ =>
    CompactScalarGradient.covariant_gradient s.window (coefficient p z.1 z.2 j l)
      (smooth p z.1 z.2 j l) a (F z.1 z.2) (D z.1 z.2) (C z.1 z.2) (hw z.1 z.2) (hC z.1 z.2))

theorem term_ae (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (j l : Fin 4) (z : Pair) :
    term s F C j l z =ᵐ[μ] fun x =>
      derivative p z.1 z.2 j l j x • F z.1 z.2 x+coefficient p z.1 z.2 j l x • C z.1 z.2 x j := by
  filter_upwards [Lp.coeFn_add (multiplyDerivative s z.1 z.2 j l j (F z.1 z.2))
      (multiply s z.1 z.2 j l (CompactScalarGradient.project s.window j (C z.1 z.2))),
    multiplyDerivative_ae s z.1 z.2 j l j (F z.1 z.2),
    multiply_ae s z.1 z.2 j l (CompactScalarGradient.project s.window j (C z.1 z.2)),
    CompactScalarGradient.project_ae s.window j (C z.1 z.2)] with x hs hd hm hp
  change term s F C j l z x=_ at hs
  rw [hs]
  change multiplyDerivative s z.1 z.2 j l j (F z.1 z.2) x+
    multiply s z.1 z.2 j l (CompactScalarGradient.project s.window j (C z.1 z.2)) x=_
  rw [hd,hm,hp]

theorem divergenceComponent_ae (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (l : Fin 4) :
    divergenceComponent s F C l =ᵐ[μ] fun x => ∑ j : Fin 4,∑ z : Pair,
      (derivative p z.1 z.2 j l j x • F z.1 z.2 x+coefficient p z.1 z.2 j l x • C z.1 z.2 x j) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun j : Fin 4 => ∑ z : Pair,term s F C j l z),
    ae_all_iff.mpr (fun j : Fin 4 => HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (term s F C j l)),
    ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun z : Pair => term_ae s F C j l z))] with x hs hi ht
  change divergenceComponent s F C l x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => (hi j).trans (Finset.sum_congr rfl (fun z _ => ht j z)))

theorem norm_divergenceComponent_le (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) (l : Fin 4) :
    ‖divergenceComponent s F C l‖≤∑ j : Fin 4,∑ z : Pair,
      (derivativeBound (V := MatrixFiber rank) s z.1 z.2 j l j*‖F z.1 z.2‖+
        bound (V := MatrixFiber rank) s z.1 z.2 j l*‖CompactScalarGradient.project s.window j (C z.1 z.2)‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  exact (norm_add_le _ _).trans (add_le_add (norm_multiplyDerivative_le s _ _ _ _ _ _)
    (norm_multiply_le s _ _ _ _ _))

theorem divergenceComponent_sub (F₁ F₂ : Values (rank := rank) s) (C₁ C₂ : Derivatives (rank := rank) s) (l : Fin 4) :
    divergenceComponent s (fun i k => F₁ i k-F₂ i k) (fun i k => C₁ i k-C₂ i k) l=
      divergenceComponent s F₁ C₁ l-divergenceComponent s F₂ C₂ l := by
  simp only [divergenceComponent,term,map_sub,sub_add_sub_comm,Finset.sum_sub_distrib]

theorem norm_divergence_le (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s) :
    ‖divergence s F C‖≤∑ l : Fin 4,∑ j : Fin 4,∑ z : Pair,
      (derivativeBound (V := MatrixFiber rank) s z.1 z.2 j l j*‖F z.1 z.2‖+
        bound (V := MatrixFiber rank) s z.1 z.2 j l*‖CompactScalarGradient.project s.window j (C z.1 z.2)‖) :=
  (HilbertArrayLp.norm_assemble_le_sum μ 2 _).trans (Finset.sum_le_sum (fun l _ => norm_divergenceComponent_le s F C l))

theorem divergence_sub (F₁ F₂ : Values (rank := rank) s) (C₁ C₂ : Derivatives (rank := rank) s) :
    divergence s (fun i k => F₁ i k-F₂ i k) (fun i k => C₁ i k-C₂ i k)=
      divergence s F₁ C₁-divergence s F₂ C₂ := by
  have he : divergenceComponent s (fun i k => F₁ i k-F₂ i k) (fun i k => C₁ i k-C₂ i k)=
      fun l => divergenceComponent s F₁ C₁ l-divergenceComponent s F₂ C₂ l :=
    funext (divergenceComponent_sub s F₁ F₂ C₁ C₂)
  dsimp only [divergence]
  rw [he,HilbertArrayLp.assemble_sub]

theorem divergenceComponent_mem (L : Submodule ℝ (MatrixFiber rank))
    (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s)
    (hF : ∀ i k,∀ᵐ x ∂μ,F i k x∈L) (hC : ∀ i k,∀ᵐ x ∂μ,∀ j,C i k x j∈L) (l : Fin 4) :
    ∀ᵐ x ∂μ,divergenceComponent s F C l x∈L := by
  filter_upwards [divergenceComponent_ae s F C l,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hF i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hC i))] with x he hF hC
  rw [he]
  exact L.sum_mem (fun j _ => L.sum_mem (fun z _ =>
    L.add_mem (L.smul_mem _ (hF z.1 z.2)) (L.smul_mem _ (hC z.1 z.2 j))))

theorem divergence_mem (L : Submodule ℝ (MatrixFiber rank))
    (F : Values (rank := rank) s) (C : Derivatives (rank := rank) s)
    (hF : ∀ i k,∀ᵐ x ∂μ,F i k x∈L) (hC : ∀ i k,∀ᵐ x ∂μ,∀ j,C i k x j∈L) :
    ∀ᵐ x ∂μ,∀ l,divergence s F C x l∈L := by
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (divergenceComponent s F C),
    ae_all_iff.mpr (divergenceComponent_mem s L F C hF hC)] with x he hl
  change divergence s F C x=_ at he
  rw [he]
  exact hl

variable {α : Type*} [MeasurableSpace α]

theorem divergenceComponent_stronglyMeasurable (F : α → Values (rank := rank) s) (C : α → Derivatives (rank := rank) s)
    (hF : ∀ i k,StronglyMeasurable (fun t => F t i k))
    (hC : ∀ i k,StronglyMeasurable (fun t => C t i k)) (l : Fin 4) :
    StronglyMeasurable (fun t => divergenceComponent s (F t) (C t) l) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro j _
  apply Finset.stronglyMeasurable_fun_sum
  intro z _
  exact ((multiplyDerivative s z.1 z.2 j l j).continuous.comp_stronglyMeasurable (hF z.1 z.2)).add
    ((multiply s z.1 z.2 j l).continuous.comp_stronglyMeasurable
      ((CompactScalarGradient.project s.window j).continuous.comp_stronglyMeasurable (hC z.1 z.2)))

theorem divergence_stronglyMeasurable (F : α → Values (rank := rank) s) (C : α → Derivatives (rank := rank) s)
    (hF : ∀ i k,StronglyMeasurable (fun t => F t i k))
    (hC : ∀ i k,StronglyMeasurable (fun t => C t i k)) :
    StronglyMeasurable (fun t => divergence s (F t) (C t)) :=
  CompactScalarGradient.stronglyMeasurable_assemble μ 2
    (fun t l => divergenceComponent s (F t) (C t) l)
    (divergenceComponent_stronglyMeasurable s F C hF hC)

end
end YangMillsUniqueness.Geometry.MetricCurvatureFlux
