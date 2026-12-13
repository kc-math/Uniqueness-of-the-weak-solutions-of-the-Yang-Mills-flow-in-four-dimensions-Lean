import YangMillsUniqueness.Geometry.BundleCoordinateGram
import YangMillsUniqueness.Geometry.ManifoldSobolevChart
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual tangent coordinate frame and its Riemannian metric

The frame is the inverse tangent trivialization, hence the derivative of
the inverse chart. Smoothness of the bundle inner product derives the
coordinate metric regularity; it is not an additional metric contract.
-/

namespace YangMillsUniqueness.Geometry.ManifoldTangentMetric
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

abbrev I := modelWithCornersSelf ℝ Domain
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

def frame (p x : M) (i : Fin 4) : TangentSpace I x :=
  BundleCoordinateGram.frame (trivializationAt Domain (TangentSpace I) p) x i
def gram (p x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  BundleCoordinateGram.gram (trivializationAt Domain (TangentSpace I) p) x
def metric (p : M) (y : Domain) : Matrix (Fin 4) (Fin 4) ℝ :=
  gram p ((chartAt Domain p).symm y)

theorem tangent_finiteDimensional (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  ((trivializationAt Domain (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (mem_chart_source Domain x)).symm.toLinearEquiv.finiteDimensional

theorem tangent_completeSpace (x : M) : CompleteSpace (TangentSpace I x) := by
  letI := tangent_finiteDimensional x
  exact FiniteDimensional.complete ℝ (TangentSpace I x)

def orthonormalFrame (x : M) : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) := by
  letI := tangent_finiteDimensional x
  have hd : Module.finrank ℝ (TangentSpace I x) = 4 := by
    change Module.finrank ℝ Domain = 4
    simp
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hd)

theorem frame_eq_inverse_chart (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source) (i : Fin 4) :
    frame p x i =
      mfderivWithin (modelWithCornersSelf ℝ Domain) I (extChartAt I p).symm
        (range I) (extChartAt I p x) (EuclideanSpace.single i 1) := by
  unfold frame BundleCoordinateGram.frame
  rw [TangentBundle.symmL_trivializationAt hx]
  rfl

theorem gram_posDef (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source) :
    (gram p x).PosDef :=
  BundleCoordinateGram.gram_posDef (trivializationAt Domain (TangentSpace I) p) hx

theorem metric_posDef (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) :
    (metric p y).PosDef := gram_posDef p ((chartAt Domain p).map_target hy)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem frame_smooth (p : M) (i : Fin 4) :
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ Domain)) (⊤ : ℕ∞)
      (fun x => (⟨x, frame p x i⟩ : TotalSpace Domain (TangentSpace I)))
      (chartAt Domain p).source := by
  let e := trivializationAt Domain (TangentSpace I) p
  have hp : ContMDiffOn I (I.prod (modelWithCornersSelf ℝ Domain)) (⊤ : ℕ∞)
      (fun x : M => (x, EuclideanSpace.single i (1 : ℝ))) (chartAt Domain p).source :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have h := (e.contMDiffOn_symm (IB := I) (n := (⊤ : ℕ∞))).comp hp
    (show MapsTo (fun x : M => (x, EuclideanSpace.single i (1 : ℝ))) (chartAt Domain p).source e.target
      from fun x hx => ⟨hx, mem_univ _⟩)
  apply h.congr
  intro x hx
  change (⟨x, e.symmL ℝ x (EuclideanSpace.single i 1)⟩ : TotalSpace Domain (TangentSpace I)) =
    e.toOpenPartialHomeomorph.symm (x, EuclideanSpace.single i 1)
  rw [e.symmL_apply hx]
  exact e.mk_symm hx _

theorem gram_smooth_entry (p : M) (i j : Fin 4) :
    ContMDiffOn I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
      (fun x => gram p x i j) (chartAt Domain p).source :=
  (frame_smooth p i).inner_bundle (frame_smooth p j)

theorem metric_smooth_entry (p : M) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => metric p y i j) (chartAt Domain p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (gram_smooth_entry p i j).comp contMDiffOn_chart_symm (chartAt Domain p).mapsTo_symm

theorem metric_continuousOn (p : M) : ContinuousOn (metric p) (chartAt Domain p).target :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (metric_smooth_entry p i j).continuousOn

theorem density_continuousOn (p : M) :
    ContinuousOn (ChartMetricGram.density (metric p)) (chartAt Domain p).target :=
  Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn (metric_continuousOn p))

end
end YangMillsUniqueness.Geometry.ManifoldTangentMetric
