import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Extracting the actual implicit branch from a parameter-preserving chart

The inverse of a chart `(p,u) -> (p,Phi(p,u))`, restricted to the target
section `(p,0)`, supplies the actual continuous implicit branch. Every
statement below is a direct property of the given open partial
homeomorphism; no inverse-function premise or analytic solver is added.
-/

namespace YangMillsUniqueness.Spatial.ParametricChartBranch
noncomputable section
open Set
open scoped Topology
variable {P X Y : Type*}
variable [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable [Zero Y]

def parameterSet (e : OpenPartialHomeomorph (P × X) (P × Y)) : Set P :=
  (fun p : P => (p,(0 : Y))) ⁻¹' e.target

def branch (e : OpenPartialHomeomorph (P × X) (P × Y)) (p : P) : X := (e.symm (p,0)).2

theorem parameterSet_open (e : OpenPartialHomeomorph (P × X) (P × Y)) :
    IsOpen (parameterSet e) :=
  e.open_target.preimage (continuous_id.prodMk continuous_const)

theorem branch_continuousOn (e : OpenPartialHomeomorph (P × X) (P × Y)) :
    ContinuousOn (branch e) (parameterSet e) :=
  (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hp => hp)).snd

section Zero
variable [Zero P] [Zero X]

theorem zero_target (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) (h0 : (0,0) ∈ e.source) (hΦ : Φ (0,0)=0) :
    (0,0) ∈ e.target := by
  have h := e.map_source h0
  rw [he,hΦ] at h
  exact h

theorem zero_parameterSet (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) (h0 : (0,0) ∈ e.source) (hΦ : Φ (0,0)=0) :
    (0 : P) ∈ parameterSet e := zero_target e Φ he h0 hΦ

theorem branch_zero (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) (h0 : (0,0) ∈ e.source) (hΦ : Φ (0,0)=0) :
    branch e 0 = 0 := by
  have h := e.left_inv h0
  rw [he,hΦ] at h
  exact congrArg Prod.snd h

end Zero

theorem inverse_section_fst (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} (hp : p ∈ parameterSet e) :
    (e.symm (p,0)).1=p := by
  have h := e.right_inv hp
  rw [he] at h
  exact congrArg Prod.fst h

theorem inverse_section_eq (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} (hp : p ∈ parameterSet e) :
    (p,branch e p)=e.symm (p,0) :=
  Prod.ext (inverse_section_fst e Φ he hp).symm rfl

theorem branch_mem_source (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} (hp : p ∈ parameterSet e) :
    (p,branch e p) ∈ e.source := by
  rw [inverse_section_eq e Φ he hp]
  exact e.map_target hp

theorem branch_equation (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} (hp : p ∈ parameterSet e) :
    Φ (p,branch e p)=0 := by
  have h := e.right_inv hp
  rw [he] at h
  have hΦ := congrArg Prod.snd h
  rw [inverse_section_eq e Φ he hp]
  exact hΦ

theorem branch_unique (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} {u : X} (hu : (p,u) ∈ e.source) (hΦ : Φ (p,u)=0) :
    u=branch e p := by
  have h := e.left_inv hu
  have hE : e (p,u)=(p,0) := by rw [he,hΦ]
  exact congrArg Prod.snd (h.symm.trans (congrArg (fun y => e.symm y) hE))

theorem unique_solution (e : OpenPartialHomeomorph (P × X) (P × Y)) (Φ : P × X → Y)
    (he : ∀ z, e z=(z.1,Φ z)) {p : P} (hp : p ∈ parameterSet e) :
    ∃! u : X, (p,u) ∈ e.source ∧ Φ (p,u)=0 := by
  refine ⟨branch e p,⟨branch_mem_source e Φ he hp,branch_equation e Φ he hp⟩,?_⟩
  intro u hu
  exact branch_unique e Φ he hu.1 hu.2

end
end YangMillsUniqueness.Spatial.ParametricChartBranch
