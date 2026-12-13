import YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFlux

/-! Literal representative formulas for the SAME bounded smooth global
metric flux operators. These expose every differentiated coefficient
and prove support properties directly from the actual Lp fields. -/

namespace YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFluxRepresentative
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge GlobalSmoothTwoFormFlux
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (B : Coefficients) (F : Values rank) (C : Gradients rank)

theorem flux_ae (j l : Fin 4) : flux B F j l =ᵐ[volume] fun x =>
    ∑ z : Pair,(B z.1 z.2 j l).scalar.value x • F z.1 z.2 x := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ
      (fun z : Pair => GlobalSmoothScalarProduct.value (B z.1 z.2 j l) (F z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => GlobalSmoothScalarProduct.value_ae (B z.1 z.2 j l) (F z.1 z.2))] with x hs hv
  change flux B F j l x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun z _ => hv z)

theorem gradient_ae (j l : Fin 4) : fluxGradient B F C j l =ᵐ[volume] fun x =>
    WithLp.toLp 2 (fun m : Fin 4 => ∑ z : Pair,
      (testDerivative (B z.1 z.2 j l).scalar.value x m • F z.1 z.2 x+
        (B z.1 z.2 j l).scalar.value x • C z.1 z.2 x m)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ
      (fun z : Pair => GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => GlobalSmoothScalarProduct.gradient_ae (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2))]
      with x hs hg
  change fluxGradient B F C j l x=_ at hs
  rw [hs]
  apply PiLp.ext
  intro m
  have he := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) m)
    (fun z : Pair => GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2) x) Finset.univ
  change (∑ z : Pair,GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2) x) m=
    ∑ z : Pair,GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2) x m at he
  change (∑ z : Pair,GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2) x) m=_
  rw [he]
  change (∑ z : Pair,GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (C z.1 z.2) x m)=
    ∑ z : Pair,(testDerivative (B z.1 z.2 j l).scalar.value x m • F z.1 z.2 x+
      (B z.1 z.2 j l).scalar.value x • C z.1 z.2 x m)
  exact Finset.sum_congr rfl (fun z _ => by rw [hg z]; rfl)

theorem divergence_ae (l : Fin 4) : divergence B F C l =ᵐ[volume] fun x =>
    ∑ j : Fin 4,∑ z : Pair,
      (testDerivative (B z.1 z.2 j l).scalar.value x j • F z.1 z.2 x+
        (B z.1 z.2 j l).scalar.value x • C z.1 z.2 x j) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ (fun j : Fin 4 => projection j (fluxGradient B F C j l)),
    ae_all_iff.mpr (fun j => projection_ae j (fluxGradient B F C j l)),
    ae_all_iff.mpr (fun j => gradient_ae B F C j l)] with x hs hp hg
  change divergence B F C l x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => by rw [hp j,hg j])

theorem divergence_support {K : Set Domain}
    (hF : ∀ i k,∀ᵐ x ∂volume,x∉K → F i k x=0)
    (hC : ∀ i k,∀ᵐ x ∂volume,x∉K → C i k x=0) (l : Fin 4) :
    ∀ᵐ x ∂volume,x∉K → divergence B F C l x=0 := by
  filter_upwards [divergence_ae B F C l,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hF i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hC i))] with x he hf hc
  intro hx
  rw [he]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro z _
  rw [hf z.1 z.2 hx,hc z.1 z.2 hx]
  simp only [PiLp.zero_apply,smul_zero,zero_add]

end
end YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFluxRepresentative
