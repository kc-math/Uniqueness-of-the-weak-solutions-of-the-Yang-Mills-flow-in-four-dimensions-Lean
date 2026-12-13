import YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphismClassification

/-! Algebraic classification on the actual ORIGINAL principal total
space, transported through the proved equivariant bundle identification.
No continuity, measurable selector or H1 realization is asserted. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeOriginalClassification
noncomputable section
open Bundle Manifold
open Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank) (proj : Z → M)
  (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "Model" => PrincipalBundleIdentification.Model G proj d
local notation "H" => PrincipalBundleIdentification.homeomorph G proj d

abbrev Automorphism := PrincipalGaugeAutomorphism.Data G Z proj d.right

def transported (F : Automorphism G proj d) :
    PrincipalGaugeAutomorphismClassification.Automorphism G c where
  equivalence := (H).toEquiv.trans (F.equivalence.trans (H).symm.toEquiv)
  projection_eq z := by
    change proj (F.equivalence (PrincipalBundleIdentification.toOriginal G proj d z))=z.proj
    rw [F.projection_eq,PrincipalBundleIdentification.toOriginal_proj G proj d]
  equivariant z q := by
    change PrincipalBundleIdentification.toModel G proj d
      (F.equivalence (PrincipalBundleIdentification.toOriginal G proj d
        (PrincipalCocycleBundle.act G c z q)))=
      PrincipalCocycleBundle.act G c
        (PrincipalBundleIdentification.toModel G proj d
          (F.equivalence (PrincipalBundleIdentification.toOriginal G proj d z))) q
    have he := PrincipalBundleIdentification.equivariant G proj d z q
    change PrincipalBundleIdentification.toOriginal G proj d (PrincipalCocycleBundle.act G c z q)=
      d.right (PrincipalBundleIdentification.toOriginal G proj d z) q at he
    rw [he,F.equivariant,PrincipalGaugeAutomorphism.toModel_right G proj d]

def multiplier (F : Automorphism G proj d) : M → G.Point :=
  PrincipalGaugeAutomorphismClassification.multiplier G c (transported G proj d F)

theorem equivalence_eq_original (F : Automorphism G proj d) :
    F.equivalence=(PrincipalGaugeAutomorphism.original G proj d (multiplier G proj d F)).equivalence := by
  apply Equiv.ext
  intro z
  apply (H).symm.injective
  change PrincipalBundleIdentification.toModel G proj d (F.equivalence z)=
    PrincipalBundleIdentification.toModel G proj d
      (PrincipalBundleIdentification.toOriginal G proj d
        ((PrincipalGaugeAutomorphism.model G c (multiplier G proj d F)).equivalence
          (PrincipalBundleIdentification.toModel G proj d z)))
  rw [PrincipalBundleIdentification.toModel_toOriginal]
  have he := congrArg (fun e : Model ≃ Model =>
      e (PrincipalBundleIdentification.toModel G proj d z))
    (PrincipalGaugeAutomorphismClassification.equivalence_eq_model G c (transported G proj d F))
  change PrincipalBundleIdentification.toModel G proj d
    (F.equivalence (PrincipalBundleIdentification.toOriginal G proj d
      (PrincipalBundleIdentification.toModel G proj d z)))=_ at he
  rwa [PrincipalBundleIdentification.toOriginal_toModel] at he

theorem ext {F R : Automorphism G proj d} (he : F.equivalence=R.equivalence) : F=R := by
  cases F
  cases R
  cases he
  rfl

theorem eq_original (F : Automorphism G proj d) :
    F=PrincipalGaugeAutomorphism.original G proj d (multiplier G proj d F) :=
  ext G proj d (equivalence_eq_original G proj d F)

theorem transported_original (q : M → G.Point) :
    transported G proj d (PrincipalGaugeAutomorphism.original G proj d q)=
      PrincipalGaugeAutomorphism.model G c q := by
  apply PrincipalGaugeAutomorphismClassification.ext G c
  apply Equiv.ext
  intro z
  change PrincipalBundleIdentification.toModel G proj d
    (PrincipalBundleIdentification.toOriginal G proj d
      ((PrincipalGaugeAutomorphism.model G c q).equivalence
        (PrincipalBundleIdentification.toModel G proj d
          (PrincipalBundleIdentification.toOriginal G proj d z))))=
    (PrincipalGaugeAutomorphism.model G c q).equivalence z
  simp only [PrincipalBundleIdentification.toModel_toOriginal]

theorem multiplier_original (q : M → G.Point) :
    multiplier G proj d (PrincipalGaugeAutomorphism.original G proj d q)=q := by
  unfold multiplier
  rw [transported_original]
  exact PrincipalGaugeAutomorphismClassification.multiplier_model G c q

def equivalence : Automorphism G proj d ≃ (M → G.Point) where
  toFun := multiplier G proj d
  invFun := PrincipalGaugeAutomorphism.original G proj d
  left_inv F := (eq_original G proj d F).symm
  right_inv := multiplier_original G proj d

theorem coordinates (F : Automorphism G proj d) (i : ι) (z : Z)
    (hz : proj z∈(d.frame i).baseSet) :
    (d.frame i (F.equivalence z)).2=
      PrincipalGaugeAutomorphism.coordinate G c (multiplier G proj d F) i (proj z)*(d.frame i z).2 := by
  rw [equivalence_eq_original G proj d F]
  exact PrincipalGaugeAutomorphism.original_coordinates G proj d (multiplier G proj d F) i z hz

end
end YangMillsUniqueness.Geometry.PrincipalGaugeOriginalClassification
