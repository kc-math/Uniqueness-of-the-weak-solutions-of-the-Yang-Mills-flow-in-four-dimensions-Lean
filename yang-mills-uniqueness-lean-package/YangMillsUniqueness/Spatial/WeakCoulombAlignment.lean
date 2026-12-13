import YangMillsUniqueness.Spatial.MatrixCoefficientProducts
import YangMillsUniqueness.Reuse.LpCommutator
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Support

/-!
# Static alignment from actual weak Coulomb tests

The fibre and spatial coefficient norms are Frobenius and Euclidean,
respectively. Holder estimates and the energy identity are derived, not
assumed. A critical Poincare--Sobolev bound and admissibility of the two
product tests remain explicit analytic inputs. These are statements about
actual functions, weak derivative tests and Bochner integrals.
-/

namespace YangMillsUniqueness.Spatial
noncomputable section
open MeasureTheory WithLp Set Filter
open Geometry
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

namespace WeakCoulombAlignment
variable {rank : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def leftTestGradient (q v : MatrixFiber rank) (D : CoefficientFiber rank) :
    CoefficientFiber rank :=
  toLp 2 (fun i => MatrixFiber.transpose (D i) * v + MatrixFiber.transpose q * D i)

def rightTestGradient (q v : MatrixFiber rank) (D : CoefficientFiber rank) :
    CoefficientFiber rank :=
  toLp 2 (fun i => D i * MatrixFiber.transpose q + v * MatrixFiber.transpose (D i))

/-- Exact algebra behind the two weak Coulomb tests. -/
theorem pointwise_testing_identity (q v d a₁ a₂ : MatrixFiber rank)
    (hd : d = q * a₂ - a₁ * q) :
    ⟪d, d⟫ = ⟪d, MatrixFiber.transpose a₁ * v - v * MatrixFiber.transpose a₂⟫ +
      ⟪a₂, MatrixFiber.transpose d * v + MatrixFiber.transpose q * d⟫ -
      ⟪a₁, d * MatrixFiber.transpose q + v * MatrixFiber.transpose d⟫ := by
  rw [inner_sub_right, inner_add_right, inner_add_right]
  rw [← MatrixFiber.inner_mul_left a₁ d v,
    ← MatrixFiber.inner_mul_right d a₂ v,
    ← MatrixFiber.inner_mul_left d a₂ v,
    ← MatrixFiber.inner_mul_left q a₂ d,
    ← MatrixFiber.inner_mul_right a₁ q d,
    ← MatrixFiber.inner_mul_right a₁ d v]
  have h : ⟪d, d⟫ = ⟪q * a₂, d⟫ - ⟪a₁ * q, d⟫ := by
    conv_lhs => rw [hd]
    rw [inner_sub_left]
    rw [← hd]
  linarith

theorem coefficient_testing_identity
    (q v : MatrixFiber rank) (D A₁ A₂ : CoefficientFiber rank)
    (hD : ∀ i, D i = q * A₂ i - A₁ i * q) :
    ⟪D, D⟫ =
      ⟪D, CoefficientFiber.adjointLeft A₁ v - CoefficientFiber.adjointRight A₂ v⟫ +
      ⟪A₂, leftTestGradient q v D⟫ - ⟪A₁, rightTestGradient q v D⟫ := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, CoefficientFiber.adjointLeft_apply,
    CoefficientFiber.adjointRight_apply, leftTestGradient, rightTestGradient,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact pointwise_testing_identity q v (D i) (A₁ i) (A₂ i) (hD i)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The L2 forcing created by the tested connection terms, using actual
bounded bilinear matrix multiplication lifted by Holder. -/
def forcing (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ) (v : Lp (MatrixFiber rank) 4 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  CoefficientFiber.adjointLeftBilin.holderL μ 4 4 2 A₁ v -
    CoefficientFiber.adjointRightBilin.holderL μ 4 4 2 A₂ v

theorem forcing_ae (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ)
    (v : Lp (MatrixFiber rank) 4 μ) :
    forcing μ A₁ A₂ v =ᵐ[μ] fun x =>
      CoefficientFiber.adjointLeft (A₁ x) (v x) -
        CoefficientFiber.adjointRight (A₂ x) (v x) := by
  filter_upwards [Lp.coeFn_sub
    (CoefficientFiber.adjointLeftBilin.holderL μ 4 4 2 A₁ v)
    (CoefficientFiber.adjointRightBilin.holderL μ 4 4 2 A₂ v),
    CoefficientFiber.adjointLeftBilin.coeFn_holder (r := (2 : ℝ≥0∞)) A₁ v,
    CoefficientFiber.adjointRightBilin.coeFn_holder (r := (2 : ℝ≥0∞)) A₂ v] with x hsub hl hr
  change (CoefficientFiber.adjointLeftBilin.holderL μ 4 4 2 A₁ v) x = _ at hl
  change (CoefficientFiber.adjointRightBilin.holderL μ 4 4 2 A₂ v) x = _ at hr
  simp only [forcing, hsub, hl, hr, CoefficientFiber.adjointLeftBilin_apply,
    CoefficientFiber.adjointRightBilin_apply, Pi.sub_apply]

theorem norm_forcing_le (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ)
    (v : Lp (MatrixFiber rank) 4 μ) :
    ‖forcing μ A₁ A₂ v‖ ≤ (‖A₁‖ + ‖A₂‖) * ‖v‖ := by
  have hl := CoefficientFiber.adjointLeftBilin.norm_holder_apply_apply_le
    (r := (2 : ℝ≥0∞)) A₁ v
  have hr := CoefficientFiber.adjointRightBilin.norm_holder_apply_apply_le
    (r := (2 : ℝ≥0∞)) A₂ v
  have hl' : ‖CoefficientFiber.adjointLeftBilin.holderL μ 4 4 2 A₁ v‖ ≤ ‖A₁‖ * ‖v‖ := by
    exact hl.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right CoefficientFiber.norm_adjointLeftBilin_le (norm_nonneg A₁))
        (norm_nonneg v))
  have hr' : ‖CoefficientFiber.adjointRightBilin.holderL μ 4 4 2 A₂ v‖ ≤ ‖A₂‖ * ‖v‖ := by
    exact hr.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right CoefficientFiber.norm_adjointRightBilin_le (norm_nonneg A₂))
        (norm_nonneg v))
  exact (norm_sub_le _ _).trans ((add_le_add hl' hr').trans_eq (add_mul _ _ _).symm)

/-- The energy identity is derived by integrating the two actual product
tests, not placed in an analytic contract. -/
theorem integral_testing_identity
    (q : X → MatrixFiber rank) (D : Lp (CoefficientFiber rank) 2 μ)
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ) (v : Lp (MatrixFiber rank) 4 μ)
    (hD : ∀ᵐ x ∂μ, ∀ i, D x i = q x * A₂ x i - A₁ x i * q x)
    (hL : Integrable (fun x => ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫) μ)
    (hR : Integrable (fun x => ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫) μ)
    (hleft : (∫ x, ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫ ∂μ) = 0)
    (hright : (∫ x, ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫ ∂μ) = 0) :
    ‖D‖ ^ 2 = ⟪D, forcing μ A₁ A₂ v⟫ := by
  have heq : (fun x => ⟪D x, D x⟫) =ᵐ[μ] fun x =>
      ⟪D x, forcing μ A₁ A₂ v x⟫ +
        ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫ -
        ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫ := by
    filter_upwards [hD, forcing_ae μ A₁ A₂ v] with x hd hf
    rw [hf]
    exact coefficient_testing_identity (q x) (v x) (D x) (A₁ x) (A₂ x) hd
  have hs := integral_sub ((L2.integrable_inner D (forcing μ A₁ A₂ v)).add hL) hR
  simp only [Pi.add_apply] at hs
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, integral_congr_ae heq, hs,
    integral_add (L2.integrable_inner D (forcing μ A₁ A₂ v)) hL, hleft, hright,
    add_zero, sub_zero]

/-- Static small-gauge alignment in actual integral norms. The Poincare
bound is explicit; the energy contraction and a.e. constancy are proved. -/
theorem ae_eq_constant_of_weak_tests
    (q : X → MatrixFiber rank) (c : MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 μ)
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ) (v : Lp (MatrixFiber rank) 4 μ)
    (hv : v =ᵐ[μ] fun x => q x - c)
    (hD : ∀ᵐ x ∂μ, ∀ i, D x i = q x * A₂ x i - A₁ x i * q x)
    (hL : Integrable (fun x => ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫) μ)
    (hR : Integrable (fun x => ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫) μ)
    (hleft : (∫ x, ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫ ∂μ) = 0)
    (hright : (∫ x, ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫ ∂μ) = 0)
    {C : ℝ} (hPS : ‖v‖ ≤ C * ‖D‖)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1) :
    D = 0 ∧ q =ᵐ[μ] (fun _ => c) := by
  have hid := integral_testing_identity μ q D A₁ A₂ v hD hL hR hleft hright
  have hb : ‖D‖ ^ 2 ≤ (C * (‖A₁‖ + ‖A₂‖)) * ‖D‖ ^ 2 := by
    calc
      ‖D‖ ^ 2 = ⟪D, forcing μ A₁ A₂ v⟫ := hid
      _ ≤ ‖D‖ * ‖forcing μ A₁ A₂ v‖ := real_inner_le_norm _ _
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_forcing_le μ A₁ A₂ v) (norm_nonneg _)
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * (C * ‖D‖)) := by gcongr
      _ = _ := by ring
  have hz : ‖D‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖D‖]
  have hDz : D = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hvn : ‖v‖ ≤ 0 := by simpa [hDz] using hPS
  have hvz : v = 0 := norm_eq_zero.mp (le_antisymm hvn (norm_nonneg v))
  refine ⟨hDz, ?_⟩
  have hva : v =ᵐ[μ] (fun _ => 0) := by
    rw [hvz]
    filter_upwards [Lp.coeFn_zero (E := MatrixFiber rank) (p := 4) (μ := μ)] with x hx
    exact hx
  filter_upwards [hv, hva] with x hx hz
  exact sub_eq_zero.mp (hx.symm.trans hz)

/-- A constant representative of an almost-everywhere group-valued map
belongs to that group. The nonzero measure premise prevents a vacuous
statement on an empty domain. -/
theorem constant_mem_of_ae_mem {G : Set (MatrixFiber rank)}
    (q : X → MatrixFiber rank) (c : MatrixFiber rank) (hμ : μ ≠ 0)
    (hq : ∀ᵐ x ∂μ, q x ∈ G) (heq : q =ᵐ[μ] fun _ => c) : c ∈ G := by
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x, hx, he⟩ := (hq.and heq).exists
  change q x = c at he
  simpa only [he] using hx

/-- Euclidean four-dimensional domain for the distributional derivative
interface. The spatial coefficient fibre has the Euclidean sum norm. -/
abbrev Domain := EuclideanSpace ℝ (Fin 4)

def domainMeasure (U : Set Domain) : Measure Domain := volume.restrict U

/-- Ordinary coordinate derivative of a smooth scalar test function. -/
def testDerivative (φ : Domain → ℝ) (x : Domain) (i : Fin 4) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Distributional first derivative, tested against actual compactly
supported smooth scalar functions. Integrability is part of the definition,
so no equality uses the convention that a nonintegrable integral is zero. -/
def WeakGradient (U : Set Domain) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) : Prop :=
  ∀ φ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i : Fin 4,
      Integrable (fun x => testDerivative φ x i • q x) (domainMeasure U) ∧
      Integrable (fun x => φ x • D x i) (domainMeasure U) ∧
      (∫ x, testDerivative φ x i • q x ∂domainMeasure U) =
        -(∫ x, φ x • D x i ∂domainMeasure U)

/-- An admissible W1,2 matrix test with its actual distributional gradient.
Proving this predicate for Sobolev products is a separate analytic task. -/
structure SobolevTest (U : Set Domain) (ψ : Domain → MatrixFiber rank)
    (Dψ : Domain → CoefficientFiber rank) : Prop where
  function_memLp : MemLp ψ 2 (domainMeasure U)
  gradient_memLp : MemLp Dψ 2 (domainMeasure U)
  weak_gradient : WeakGradient U ψ Dψ

/-- The weak formulation of co-closedness with zero normal boundary value:
it applies to all W1,2 potential tests, including those nonzero on the
boundary. This definition does not assert a trace theorem. -/
def WeakNormalCoulomb (U : Set Domain) (A : Domain → CoefficientFiber rank) : Prop :=
  ∀ ψ Dψ, SobolevTest U ψ Dψ →
    Integrable (fun x => ⟪A x, Dψ x⟫) (domainMeasure U) →
    (∫ x, ⟪A x, Dψ x⟫ ∂domainMeasure U) = 0

/-- The genuine spatial average. Applications use a nonempty finite-volume
domain and an integrable map. -/
def spatialMean (U : Set Domain) (q : Domain → MatrixFiber rank) : MatrixFiber rank :=
  ((domainMeasure U).real Set.univ)⁻¹ • (∫ x, q x ∂domainMeasure U)

/-- The critical mean-zero Poincare--Sobolev inequality on the domain,
expressed for genuine distributional gradients and integral norm classes.
This analytic inequality is explicitly assumed, not manufactured from the
conclusion of alignment. -/
def CriticalPoincareSobolev (U : Set Domain) (C : ℝ) : Prop :=
  ∀ (q : Domain → MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (v : Lp (MatrixFiber rank) 4 (domainMeasure U)),
    MemLp q 2 (domainMeasure U) → Integrable q (domainMeasure U) →
    WeakGradient U q D →
    v =ᵐ[domainMeasure U] (fun x => q x - spatialMean U q) →
    ‖v‖ ≤ C * ‖D‖

/-- Static small normal Coulomb alignment. No comparison energy inequality
is assumed: the two admissible product tests derive it, Holder bounds the
actual Lp multiplication, and critical Poincare--Sobolev closes the proof.
The group conclusion is genuine membership of the computed spatial mean.

This is not yet an application to the paper's weak flow: construction of
its initial Sobolev traces, the product-rule instances below, and the
critical domain inequality remain explicit hypotheses. -/
theorem mean_alignment_of_weak_normal_coulomb
    (U : Set Domain) (q : Domain → MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (v : Lp (MatrixFiber rank) 4 (domainMeasure U))
    (hq : MemLp q 2 (domainMeasure U)) (hqi : Integrable q (domainMeasure U))
    (hgrad : WeakGradient U q D)
    (hv : v =ᵐ[domainMeasure U] fun x => q x - spatialMean U q)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    (hleftTest : SobolevTest U
      (fun x => MatrixFiber.transpose (q x) * (q x - spatialMean U q))
      (fun x => leftTestGradient (q x) (v x) (D x)))
    (hrightTest : SobolevTest U
      (fun x => (q x - spatialMean U q) * MatrixFiber.transpose (q x))
      (fun x => rightTestGradient (q x) (v x) (D x)))
    (hL : Integrable (fun x => ⟪A₂ x, leftTestGradient (q x) (v x) (D x)⟫)
      (domainMeasure U))
    (hR : Integrable (fun x => ⟪A₁ x, rightTestGradient (q x) (v x) (D x)⟫)
      (domainMeasure U))
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1)
    {G : Set (MatrixFiber rank)} (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G)
    (hμ : domainMeasure U ≠ 0) :
    D = 0 ∧ q =ᵐ[domainMeasure U] (fun _ => spatialMean U q) ∧ spatialMean U q ∈ G := by
  have hl := hC₂ _ _ hleftTest hL
  have hr := hC₁ _ _ hrightTest hR
  obtain ⟨hd, he⟩ := ae_eq_constant_of_weak_tests (domainMeasure U) q (spatialMean U q)
    D A₁ A₂ v hv hrelative hL hR hl hr (hPS q D v hq hqi hgrad hv) hsmall
  exact ⟨hd, he, constant_mem_of_ae_mem (domainMeasure U) q (spatialMean U q) hμ hG he⟩

end WeakCoulombAlignment
end
end YangMillsUniqueness.Spatial
