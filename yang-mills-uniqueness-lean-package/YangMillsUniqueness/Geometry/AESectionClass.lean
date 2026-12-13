import Mathlib.MeasureTheory.Measure.Restrict

/-! Classes of actual dependent sections under almost-everywhere
equality. This quotient imposes no pointwise regularity outside the
measure support; local Sobolev regularity is imposed separately. -/

namespace YangMillsUniqueness.Geometry.AESectionClass
noncomputable section
open MeasureTheory Filter
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X → Type*)

def setoid : Setoid (∀ x, S x) where
  r s t := ∀ᵐ x ∂μ, s x = t x
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ hx => hx.symm,
    fun h k => h.and k |>.mono fun _ hx => hx.1.trans hx.2⟩

abbrev Space := Quotient (setoid μ S)
def mk (s : ∀ x, S x) : Space μ S := Quotient.mk _ s
def representative (a : Space μ S) : ∀ x, S x := Quotient.out a

theorem mk_eq_iff (s t : ∀ x, S x) : mk μ S s = mk μ S t ↔ ∀ᵐ x ∂μ, s x = t x :=
  Quotient.eq

theorem mk_representative (a : Space μ S) : mk μ S (representative μ S a) = a := Quotient.out_eq a

theorem representative_mk (s : ∀ x, S x) : ∀ᵐ x ∂μ, representative μ S (mk μ S s) x = s x :=
  (mk_eq_iff μ S _ _).mp (mk_representative μ S (mk μ S s))

end
end YangMillsUniqueness.Geometry.AESectionClass
