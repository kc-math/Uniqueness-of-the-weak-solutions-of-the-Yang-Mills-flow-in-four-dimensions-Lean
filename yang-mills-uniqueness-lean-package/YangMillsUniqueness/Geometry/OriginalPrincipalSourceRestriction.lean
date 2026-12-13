import YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference

/-! Restrict the GIVEN classical principal source to a smaller time set
without changing any local potential, reference difference or global field. -/
namespace YangMillsUniqueness.Geometry.OriginalPrincipalSourceRestriction
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J K : Set ℝ}

def restrict (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hK : K⊆J) :
    OriginalPrincipalSmoothSourceDifference.Data G c K where
  potential := s.potential
  lie := fun t ht=>s.lie t (hK ht)
  affine := fun t ht=>s.affine t (hK ht)
  smooth := fun i p n=>(s.smooth i p n).mono (prod_mono hK Subset.rfl)

omit [T2Space M] [CompactSpace M] in
/-- Restriction retains the SAME full principal potential, including its
affine transition term, at every time and every original frame. -/
theorem potential_restrict (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hK : K⊆J) :
    (restrict G c s hK).potential=s.potential := rfl

/-- The actual global reference-subtracted field is unchanged, with
pointwise equality rather than an extra coordinate compatibility premise. -/
theorem field_restrict (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hK : K⊆J) :
    OriginalPrincipalSmoothSourceDifference.field G c (restrict G c s hK)=
      OriginalPrincipalSmoothSourceDifference.field G c s := rfl

end
end YangMillsUniqueness.Geometry.OriginalPrincipalSourceRestriction
