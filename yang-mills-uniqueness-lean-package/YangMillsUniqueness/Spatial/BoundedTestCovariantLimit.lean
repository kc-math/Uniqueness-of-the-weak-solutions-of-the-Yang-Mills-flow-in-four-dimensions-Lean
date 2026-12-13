import YangMillsUniqueness.Analysis.BoundedCommutatorLimit
import YangMillsUniqueness.Spatial.BoundedTestCovariantTensor
import YangMillsUniqueness.Spatial.HilbertArrayContinuity

/-! Strong L2 convergence of the actual covariant weak-test tensors under
bounded convergence in measure of test values and strong L2 convergence
of test derivatives. The fixed physical coefficient remains bare L2. -/

namespace YangMillsUniqueness.Spatial.BoundedTestCovariantLimit
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private def coordinate {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] (i : ι) :
    Lp (PiLp 2 (fun _ : ι => V)) 2 μ →L[ℝ] Lp V 2 μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => V) i).compLpL 2 μ

private theorem coordinate_ae {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : ι) (z : Lp (PiLp 2 (fun _ : ι => V)) 2 μ) :
    coordinate μ (V := V) i z =ᵐ[μ] fun x => z x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => V) i).coeFn_compLpL z

private theorem reconstruct {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Lp (PiLp 2 (fun _ : ι => V)) 2 μ) :
    HilbertArrayLp.assemble μ 2 (fun i => coordinate μ (V := V) i z)=z := by
  apply Lp.ext
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun i => coordinate μ (V := V) i z),
    ae_all_iff.mpr (fun i => coordinate_ae μ i z)] with x ha hc
  rw [ha]
  apply PiLp.ext
  intro i
  exact hc i

private theorem tendsto_of_coordinates {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {z : ℕ → Lp (PiLp 2 (fun _ : ι => V)) 2 μ}
    {z₀ : Lp (PiLp 2 (fun _ : ι => V)) 2 μ}
    (h : ∀ i, Tendsto (fun n => coordinate μ (V := V) i (z n)) atTop (𝓝 (coordinate μ (V := V) i z₀))) :
    Tendsto z atTop (𝓝 z₀) := by
  have hl := HilbertArrayLp.tendsto_assemble μ 2 h
  simpa only [reconstruct] using hl

variable {rank : ℕ}

private def entry (i j : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  (coordinate μ (V := MatrixFiber rank) j).comp (coordinate μ (V := CoefficientFiber rank) i)

private theorem entry_ae (i j : Fin 4) (z : Lp (TensorFiber rank) 2 μ) :
    entry μ i j z =ᵐ[μ] fun x => z x i j := by
  filter_upwards [coordinate_ae μ j (coordinate μ (V := CoefficientFiber rank) i z),coordinate_ae μ i z] with x hj hi
  change coordinate μ (V := MatrixFiber rank) j (coordinate μ (V := CoefficientFiber rank) i z) x=_
  rw [hj,hi]

private theorem entry_cross_ae (i j : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    entry μ i j (BoundedTestCovariantTensor.cross μ a ψ) =ᵐ[μ] fun x => ⁅a x i,ψ x j⁆ := by
  filter_upwards [entry_ae μ i j (BoundedTestCovariantTensor.cross μ a ψ),
    BoundedTestCovariantTensor.cross_ae μ a ψ] with x he hc
  rw [he,hc]
  rfl

theorem tendsto_cross (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ) {C : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖ψ n x‖≤C) (hb₀ : ∀ᵐ x ∂μ, ‖ψ₀ x‖≤C)
    (hlim : ∀ j : Fin 4, TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j)) :
    Tendsto (fun n => BoundedTestCovariantTensor.cross μ a (ψ n)) atTop
      (𝓝 (BoundedTestCovariantTensor.cross μ a ψ₀)) := by
  apply tendsto_of_coordinates μ
  intro i
  apply tendsto_of_coordinates μ
  intro j
  have ha : MemLp (fun x => a x i) 2 μ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp a)
  have hs (n : ℕ) : AEStronglyMeasurable (fun x => ψ n x j) μ :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp_memLp' (Lp.memLp (ψ n))).aestronglyMeasurable
  have hs₀ : AEStronglyMeasurable (fun x => ψ₀ x j) μ :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp_memLp' (Lp.memLp ψ₀)).aestronglyMeasurable
  have hsb (n : ℕ) : ∀ᵐ x ∂μ, ‖ψ n x j‖≤C :=
    (hb n).mono (fun x h => (PiLp.norm_apply_le (ψ n x) j).trans h)
  have hs₀b : ∀ᵐ x ∂μ, ‖ψ₀ x j‖≤C :=
    hb₀.mono (fun x h => (PiLp.norm_apply_le (ψ₀ x) j).trans h)
  have hr : Tendsto (fun n => eLpNorm (fun x => ⁅a x i,ψ n x j⁆-⁅a x i,ψ₀ x j⁆) 2 μ) atTop (𝓝 0) := by
    simpa only [Ring.lie_def] using
      BoundedCommutatorLimit.tendsto_commutator_of_inMeasure ha hs hs₀ hsb hs₀b (hlim j)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  have he (n : ℕ) : eLpNorm
      ((entry μ i j (BoundedTestCovariantTensor.cross μ a (ψ n)) : X → MatrixFiber rank)-
        (entry μ i j (BoundedTestCovariantTensor.cross μ a ψ₀) : X → MatrixFiber rank)) 2 μ=
      eLpNorm (fun x => ⁅a x i,ψ n x j⁆-⁅a x i,ψ₀ x j⁆) 2 μ :=
    eLpNorm_congr_ae ((entry_cross_ae μ i j a (ψ n)).sub (entry_cross_ae μ i j a ψ₀))
  exact (tendsto_congr he).mpr hr

theorem tendsto_perturbation (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ) {C : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖ψ n x‖≤C) (hb₀ : ∀ᵐ x ∂μ, ‖ψ₀ x‖≤C)
    (hlim : ∀ j : Fin 4, TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j)) :
    Tendsto (fun n => BoundedTestCovariantTensor.perturbation μ (ψ n) a) atTop
      (𝓝 (BoundedTestCovariantTensor.perturbation μ ψ₀ a)) :=
  (((BoundedTestCovariantTensor.exteriorLp μ).continuous.tendsto _).comp
    (tendsto_cross μ a ψ ψ₀ hb hb₀ hlim)).neg

theorem tendsto_full (a : Lp (CoefficientFiber rank) 2 μ)
    (D : ℕ → Lp (TensorFiber rank) 2 μ) (D₀ : Lp (TensorFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ) {C : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖ψ n x‖≤C) (hb₀ : ∀ᵐ x ∂μ, ‖ψ₀ x‖≤C)
    (hlim : ∀ j : Fin 4, TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j))
    (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun n => BoundedTestCovariantTensor.full μ (D n) a (ψ n)) atTop
      (𝓝 (BoundedTestCovariantTensor.full μ D₀ a ψ₀)) :=
  (((BoundedTestCovariantTensor.exteriorLp μ).continuous.tendsto _).comp hD).add
    (tendsto_perturbation μ a ψ ψ₀ hb hb₀ hlim)

theorem tendsto_curvature_pairing (F : Lp (TensorFiber rank) 2 μ)
    (a : Lp (CoefficientFiber rank) 2 μ)
    (D : ℕ → Lp (TensorFiber rank) 2 μ) (D₀ : Lp (TensorFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ) {C : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖ψ n x‖≤C) (hb₀ : ∀ᵐ x ∂μ, ‖ψ₀ x‖≤C)
    (hlim : ∀ j : Fin 4, TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j))
    (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun n => inner ℝ F (BoundedTestCovariantTensor.full μ (D n) a (ψ n))) atTop
      (𝓝 (inner ℝ F (BoundedTestCovariantTensor.full μ D₀ a ψ₀))) :=
  tendsto_const_nhds.inner (tendsto_full μ a D D₀ ψ ψ₀ hb hb₀ hlim hD)

end
end YangMillsUniqueness.Spatial.BoundedTestCovariantLimit
