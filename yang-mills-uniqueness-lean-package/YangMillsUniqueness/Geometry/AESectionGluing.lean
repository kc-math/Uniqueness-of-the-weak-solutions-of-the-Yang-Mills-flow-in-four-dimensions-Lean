import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Gluing actual dependent sections up to almost-everywhere equality

A countable measurable cover and pairwise AE agreement produce one
section agreeing with every local section. Only countably many null
sets are intersected. The choice of chart at a point need not itself be
measurable: the resulting section agrees AE with the local measurable
representatives. Global measurability is proved separately below.
-/

namespace YangMillsUniqueness.Geometry.AESectionGluing
noncomputable section
open MeasureTheory Set Filter
variable {X ι : Type*} [MeasurableSpace X] [Countable ι] (μ : Measure X)
  (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
  {S : X → Type*} (s : ι → ∀ x, S x)

def index (x : X) : ι := Classical.choose (hcover x)
omit [MeasurableSpace X] [Countable ι] in
theorem index_mem (x : X) : x ∈ U (index U hcover x) := Classical.choose_spec (hcover x)
def glue (x : X) : S x := s (index U hcover x) x

variable (hcompat : ∀ i j, ∀ᵐ x ∂μ.restrict (U i ∩ U j), s i x = s j x)

include hU hcompat in
theorem glue_ae (i : ι) : ∀ᵐ x ∂μ.restrict (U i), glue U hcover s x = s i x := by
  have hj (j : ι) : ∀ᵐ x ∂μ.restrict (U i), x ∈ U j → s j x = s i x := by
    apply (ae_restrict_iff' (hU j)).mp
    rw [Measure.restrict_restrict (hU j)]
    exact hcompat j i
  filter_upwards [ae_all_iff.mpr hj] with x hx
  exact hx (index U hcover x) (index_mem U hcover x)

include hU in
theorem unique {t : ∀ x, S x} (ht : ∀ i, ∀ᵐ x ∂μ.restrict (U i), t x = s i x) :
    ∀ᵐ x ∂μ, t x = glue U hcover s x := by
  have hh (i : ι) : ∀ᵐ x ∂μ, x ∈ U i → t x = s i x := (ae_restrict_iff' (hU i)).mp (ht i)
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact hx (index U hcover x) (index_mem U hcover x)

include hU hcompat in
theorem aemeasurable_glue {Y : Type*} [MeasurableSpace Y] (φ : ∀ x, S x → Y)
    (hm : ∀ i, AEMeasurable (fun x => φ x (s i x)) (μ.restrict (U i))) :
    AEMeasurable (fun x => φ x (glue U hcover s x)) μ := by
  have hlocal (i : ι) : AEMeasurable (fun x => φ x (glue U hcover s x)) (μ.restrict (U i)) :=
    (hm i).congr ((glue_ae μ U hU hcover s hcompat i).mono fun x hx => congrArg (φ x) hx.symm)
  have hcov : (⋃ i, U i) = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (hcover x))
  have h := AEMeasurable.iUnion hlocal
  rwa [hcov, Measure.restrict_univ] at h

end
end YangMillsUniqueness.Geometry.AESectionGluing
