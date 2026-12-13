import YangMillsUniqueness.Geometry.PrincipalBundleIdentification

/-! Algebraic principal automorphisms on the actual cocycle bundle and
its actual original total space. No continuity of a rough gauge is
asserted, and no original-to-canonical Sobolev identification is assumed. -/

namespace YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphism
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank)

/-- A literal fiber-preserving, right-equivariant bijection. This is an
algebraic automorphism; regularity is a separate property. -/
structure Data (P : Type*) (projection : P → M) (right : P → G.Point → P) where
  equivalence : P ≃ P
  projection_eq : ∀ z, projection (equivalence z) = projection z
  equivariant : ∀ z q, equivalence (right z q) = right (equivalence z) q

omit [TopologicalSpace Z] in
def model (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
    (q : M → G.Point) : Data G (PrincipalCocycleBundle.Total G c)
      TotalSpace.proj (PrincipalCocycleBundle.act G c) where
  equivalence :=
    { toFun := fun z => ⟨z.proj,q z.proj*(show G.Point from z.snd)⟩
      invFun := fun z => ⟨z.proj,(q z.proj)⁻¹*(show G.Point from z.snd)⟩
      left_inv := by
        rintro ⟨x,p⟩
        change (⟨x,(q x)⁻¹*(q x*(show G.Point from p))⟩ : PrincipalCocycleBundle.Total G c)=⟨x,p⟩
        rw [← mul_assoc,inv_mul_cancel,one_mul]
      right_inv := by
        rintro ⟨x,p⟩
        change (⟨x,q x*((q x)⁻¹*(show G.Point from p))⟩ : PrincipalCocycleBundle.Total G c)=⟨x,p⟩
        rw [← mul_assoc,mul_inv_cancel,one_mul] }
  projection_eq _ := rfl
  equivariant z p := by
    change (⟨z.proj,q z.proj*((show G.Point from z.snd)*p)⟩ : PrincipalCocycleBundle.Total G c)=
      ⟨z.proj,(q z.proj*(show G.Point from z.snd))*p⟩
    rw [mul_assoc]

omit [TopologicalSpace Z] in
def coordinate (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
    (q : M → G.Point) (i : ι) (x : M) : G.Point :=
  c.transition (c.indexAt x) i x*q x*(c.transition (c.indexAt x) i x)⁻¹

omit [TopologicalSpace Z] in
theorem model_coordinates (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
    (q : M → G.Point) (i : ι) (z : PrincipalCocycleBundle.Total G c) :
    ((PrincipalCocycleBundle.core G c).localTriv i ((model G c q).equivalence z)).2=
      coordinate G c q i z.proj*((PrincipalCocycleBundle.core G c).localTriv i z).2 := by
  change c.transition (c.indexAt z.proj) i z.proj*(q z.proj*(show G.Point from z.snd))=
    (c.transition (c.indexAt z.proj) i z.proj*q z.proj*
      (c.transition (c.indexAt z.proj) i z.proj)⁻¹)*
      (c.transition (c.indexAt z.proj) i z.proj*(show G.Point from z.snd))
  simp only [mul_assoc,inv_mul_cancel_left]

variable (proj : Z → M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)

theorem toModel_right (z : Z) (p : G.Point) :
    PrincipalBundleIdentification.toModel G proj d (d.right z p)=
      PrincipalCocycleBundle.act G (PrincipalBundleAtlas.cocycle G proj d)
        (PrincipalBundleIdentification.toModel G proj d z) p := by
  apply (PrincipalBundleIdentification.homeomorph G proj d).injective
  rw [PrincipalBundleIdentification.equivariant]
  change PrincipalBundleIdentification.toOriginal G proj d
      (PrincipalBundleIdentification.toModel G proj d (d.right z p))=
    d.right (PrincipalBundleIdentification.toOriginal G proj d
      (PrincipalBundleIdentification.toModel G proj d z)) p
  rw [PrincipalBundleIdentification.toOriginal_toModel,PrincipalBundleIdentification.toOriginal_toModel]

/-- Transport of the literal model action through the proved original
principal-bundle identification, preserving its actual right action. -/
def original (q : M → G.Point) : Data G Z proj d.right where
  equivalence :=
    (PrincipalBundleIdentification.homeomorph G proj d).symm.toEquiv |>.trans
      ((model G (PrincipalBundleAtlas.cocycle G proj d) q).equivalence.trans
        (PrincipalBundleIdentification.homeomorph G proj d).toEquiv)
  projection_eq z := by
    change proj (PrincipalBundleIdentification.toOriginal G proj d
      ((model G (PrincipalBundleAtlas.cocycle G proj d) q).equivalence
        (PrincipalBundleIdentification.toModel G proj d z)))=proj z
    rw [PrincipalBundleIdentification.toOriginal_proj G proj d]
    rfl
  equivariant z p := by
    change PrincipalBundleIdentification.toOriginal G proj d
      ((model G (PrincipalBundleAtlas.cocycle G proj d) q).equivalence
        (PrincipalBundleIdentification.toModel G proj d (d.right z p)))=_
    rw [toModel_right,(model G (PrincipalBundleAtlas.cocycle G proj d) q).equivariant]
    exact PrincipalBundleIdentification.equivariant G proj d _ p

theorem original_coordinates (q : M → G.Point) (i : ι) (z : Z)
    (hz : proj z∈(d.frame i).baseSet) :
    (d.frame i ((original G proj d q).equivalence z)).2=
      coordinate G (PrincipalBundleAtlas.cocycle G proj d) q i (proj z)*(d.frame i z).2 := by
  change (d.frame i (PrincipalBundleIdentification.toOriginal G proj d
    ((model G (PrincipalBundleAtlas.cocycle G proj d) q).equivalence
      (PrincipalBundleIdentification.toModel G proj d z)))).2=_
  rw [PrincipalBundleIdentification.original_coordinates G proj d i _ hz,
    model_coordinates,PrincipalBundleIdentification.model_coordinates G proj d i z hz]
  rfl

end
end YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphism
