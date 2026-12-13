import YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphism

/-! Every actual algebraic principal automorphism of the cocycle model
is multiplication by its value on the identity section. Regularity is
separate; no measurable default-frame selector is asserted. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphismClassification
noncomputable section
open Bundle Manifold
open Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Automorphism := PrincipalGaugeAutomorphism.Data G (PrincipalCocycleBundle.Total G c)
  TotalSpace.proj (PrincipalCocycleBundle.act G c)

def multiplier (F : Automorphism G c) (x : M) : G.Point :=
  show G.Point from (F.equivalence (⟨x,(1 : G.Point)⟩ : PrincipalCocycleBundle.Total G c)).snd

theorem applied (F : Automorphism G c) (x : M) (p : G.Point) :
    F.equivalence (⟨x,p⟩ : PrincipalCocycleBundle.Total G c)=
      ⟨x,multiplier G c F x*p⟩ := by
  have he := F.equivariant (⟨x,(1 : G.Point)⟩ : PrincipalCocycleBundle.Total G c) p
  have hp := F.projection_eq (⟨x,(1 : G.Point)⟩ : PrincipalCocycleBundle.Total G c)
  rcases hw : F.equivalence (⟨x,(1 : G.Point)⟩ : PrincipalCocycleBundle.Total G c) with ⟨y,q⟩
  rw [hw] at hp he
  change y=x at hp
  subst y
  have hm : multiplier G c F x=(show G.Point from q) := by
    unfold multiplier
    rw [hw]
  change F.equivalence (⟨x,(1 : G.Point)*p⟩ : PrincipalCocycleBundle.Total G c)=⟨x,(show G.Point from q)*p⟩ at he
  rw [one_mul] at he
  rw [hm]
  exact he

theorem equivalence_eq_model (F : Automorphism G c) :
    F.equivalence=(PrincipalGaugeAutomorphism.model G c (multiplier G c F)).equivalence := by
  apply Equiv.ext
  rintro ⟨x,p⟩
  exact applied G c F x p

theorem ext {F H : Automorphism G c} (he : F.equivalence=H.equivalence) : F=H := by
  cases F
  cases H
  cases he
  rfl

theorem eq_model (F : Automorphism G c) :
    F=PrincipalGaugeAutomorphism.model G c (multiplier G c F) :=
  ext G c (equivalence_eq_model G c F)

theorem multiplier_model (q : M → G.Point) :
    multiplier G c (PrincipalGaugeAutomorphism.model G c q)=q := by
  funext x
  change q x*1=q x
  exact mul_one _

def equivalence : Automorphism G c ≃ (M → G.Point) where
  toFun := multiplier G c
  invFun := PrincipalGaugeAutomorphism.model G c
  left_inv F := (eq_model G c F).symm
  right_inv := multiplier_model G c

theorem coordinates (F : Automorphism G c) (i : ι) (z : PrincipalCocycleBundle.Total G c) :
    ((PrincipalCocycleBundle.core G c).localTriv i (F.equivalence z)).2=
      PrincipalGaugeAutomorphism.coordinate G c (multiplier G c F) i z.proj*
        ((PrincipalCocycleBundle.core G c).localTriv i z).2 := by
  rw [equivalence_eq_model G c F]
  exact PrincipalGaugeAutomorphism.model_coordinates G c (multiplier G c F) i z

end
end YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphismClassification
