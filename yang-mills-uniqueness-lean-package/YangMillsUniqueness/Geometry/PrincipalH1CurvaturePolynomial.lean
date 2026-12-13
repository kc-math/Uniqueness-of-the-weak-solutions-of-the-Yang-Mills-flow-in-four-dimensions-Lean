import YangMillsUniqueness.Geometry.PrincipalH1LocalCurvature
import YangMillsUniqueness.Geometry.CompactPrincipalReferenceCurvature
import YangMillsUniqueness.Geometry.WeakReferenceCovariantComponents

/-! The actual initial local curvature is reference curvature plus the
antisymmetrized reference derivative and the quadratic commutator.
Christoffel symmetry and the constructed principal reference action give
this identity; no curvature-variation or gluing assumption is supplied. -/

namespace YangMillsUniqueness.Geometry.PrincipalH1CurvaturePolynomial
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

abbrev covariant (i : Index (rank := rank) (E := E)) :=
  CompactReferenceWeakH1.covariant (frames i) (centers i) (patches i) (CompactWeakReferenceTensor.frameDomain i)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem covariant_exterior (i : Index (rank := rank) (E := E))
    (z : OneFormH1Space.Space (rank := rank) (patches i).U) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      covariant i z y b a-covariant i z y a b=
        OneFormH1Space.derivative (patches i).U z y b a-OneFormH1Space.derivative (patches i).U z y a b+
          ⁅BundleFiniteCurvatureConnection.reference G d i y a,OneFormH1Space.value (patches i).U z y b⁆-
          ⁅BundleFiniteCurvatureConnection.reference G d i y b,OneFormH1Space.value (patches i).U z y a⁆ := by
  filter_upwards [WeakReferenceCovariantComponents.covariant_ae (patches i) (frames i)
    (CompactWeakReferenceTensor.frameDomain i) z,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hc hy
  intro a b
  have hsym (k : Fin 4) : MetricChristoffelCurvature.christoffel (ManifoldTangentMetric.metric (centers i)) y k a b=
      MetricChristoffelCurvature.christoffel (ManifoldTangentMetric.metric (centers i)) y k b a :=
    ChartCovariantL2.christoffel_symm_at (patches i).window (ManifoldTangentMetric.metric (centers i))
      (fun _ h => ManifoldTangentMetric.metric_posDef (centers i) h) ((patches i).patch_target hy) k a b
  rw [hc b a,hc a b,
    CompactPrincipalReference.coefficient_action G d i (centers i)
      (BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy)),
    CompactPrincipalReference.coefficient_action G d i (centers i)
      (BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy))]
  simp_rw [hsym]
  simp only [BundleFiniteCurvatureConnection.reference,PiLp.toLp_apply]
  abel

theorem reference_eq_zero_initial (i : Index (rank := rank) (E := E)) :
    PrincipalH1LocalCurvature.curvature G d i (0 : PrincipalLieH1Atlas.space (E := E) G)=
      CompactPrincipalReferenceCurvature.localLp G d i := by
  apply PrincipalH1LocalCurvature.curvature_unique G d i 0
  have h := CompactPrincipalReferenceCurvature.weak_curvature G d i
  change WeakCurvature (patches i).U (BundleFiniteCurvatureConnection.localConnection G d i 0)
    (CompactPrincipalReferenceCurvature.localLp G d i) at h
  exact h

abbrev localH1 (i : Index (rank := rank) (E := E))
    (z : PrincipalLieH1Atlas.space (E := E) G) := BundleAtlasH1Space.localValue centers patches frames i z.val

theorem local_polynomial (i : Index (rank := rank) (E := E))
    (z : PrincipalLieH1Atlas.space (E := E) G) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      PrincipalH1LocalCurvature.curvature G d i z y a b=
        CompactPrincipalReferenceCurvature.localLp G d i y a b+
          covariant i (localH1 G i z) y b a-covariant i (localH1 G i z) y a b+
          ⁅OneFormH1Space.value (patches i).U (localH1 G i z) y a,
            OneFormH1Space.value (patches i).U (localH1 G i z) y b⁆ := by
  let R := PrincipalH1LocalCurvature.referenceGraph G d i
  let A := localH1 G i z
  have he0 : PrincipalH1LocalCurvature.localGraph G d i (0 : PrincipalLieH1Atlas.space (E := E) G)=R := by
    simp only [PrincipalH1LocalCurvature.localGraph,Submodule.coe_zero,map_zero,add_zero,R]
  have hD : OneFormH1Space.derivative (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z)=
      OneFormH1Space.derivative (patches i).U R+OneFormH1Space.derivative (patches i).U A := map_add _ _ _
  have hF0 := OpenOneFormCurvature.curvature_ae (patches i).U
    (PrincipalH1LocalCurvature.localGraph G d i 0) (PrincipalH1LocalCurvature.localGraph_memLp_four G d i 0)
  change ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
    PrincipalH1LocalCurvature.curvature G d i 0 y a b=_ at hF0
  rw [reference_eq_zero_initial G d i,he0] at hF0
  have hFt := OpenOneFormCurvature.curvature_ae (patches i).U
    (PrincipalH1LocalCurvature.localGraph G d i z) (PrincipalH1LocalCurvature.localGraph_memLp_four G d i z)
  filter_upwards [hF0,hFt,PrincipalH1LocalCurvature.referenceGraph_value_ae G d i,
    PrincipalH1LocalCurvature.localGraph_value_ae G d i z,
    Lp.coeFn_add (OneFormH1Space.derivative (patches i).U R) (OneFormH1Space.derivative (patches i).U A),
    covariant_exterior G d i A] with y h0 ht hr hv hd hc
  intro a b
  change ∀ a b, PrincipalH1LocalCurvature.curvature G d i z y a b=_ at ht
  rw [ht a b,hD,hd]
  change _=_ at hv
  have hv' : OneFormH1Space.value (patches i).U (PrincipalH1LocalCurvature.localGraph G d i z) y=
      BundleFiniteCurvatureConnection.reference G d i y+OneFormH1Space.value (patches i).U A y := hv
  have hr' : OneFormH1Space.value (patches i).U R y=BundleFiniteCurvatureConnection.reference G d i y := hr
  rw [hv']
  have hc' := hc a b
  have hreplace : CompactPrincipalReferenceCurvature.localLp G d i y a b+
      covariant i A y b a-covariant i A y a b=
      CompactPrincipalReferenceCurvature.localLp G d i y a b+(covariant i A y b a-covariant i A y a b) := by abel
  rw [hreplace,hc',h0 a b,hr']
  dsimp only [Pi.add_apply,PiLp.add_apply]
  simp only [Ring.lie_def]
  noncomm_ring

end
end YangMillsUniqueness.Geometry.PrincipalH1CurvaturePolynomial
