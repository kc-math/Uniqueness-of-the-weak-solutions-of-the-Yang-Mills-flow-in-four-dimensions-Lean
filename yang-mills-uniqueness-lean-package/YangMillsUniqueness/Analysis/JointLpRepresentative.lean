import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A jointly measurable representative of a strongly measurable L2 curve

The arbitrary quotient-selected representatives of an `Lp` curve need
not be jointly measurable.  We instead choose fast simple approximations
measurably in the curve parameter and take their pointwise limit.  The
result represents every parameter section, with a possibly different
spatial null set at each parameter.  No joint-representative hypothesis
is imposed on the input curve.
-/

namespace YangMillsUniqueness.JointLpRepresentative
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {Y X V : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [NormedAddCommGroup V] [CompleteSpace V] [SecondCountableTopology V]
  {μ : Measure X}

omit [CompleteSpace V] in
private theorem simple_joint (f : SimpleFunc Y (Lp V 2 μ)) :
    StronglyMeasurable (fun p : Y × X => f p.1 p.2) := by
  borelize V
  borelize ↥(Lp V 2 μ)
  have h : Measurable (fun p : f.range × X => (p.1.val : Lp V 2 μ) p.2) :=
    measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable j.val).measurable
  have hm : Measurable (fun p : Y × X =>
      ((⟨f p.1, SimpleFunc.mem_range_self f p.1⟩ : f.range), p.2)) :=
    ((f.measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd
  exact (h.comp hm).stronglyMeasurable

private def error (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem error_pos (n : ℕ) : 0 < error n := by
  exact pow_pos (by norm_num) n

private theorem error_antitone : Antitone error := by
  apply antitone_nat_of_succ_le
  intro n
  dsimp only [error]
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private theorem error_tendsto : Tendsto error atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

omit [CompleteSpace V] [SecondCountableTopology V] in
private theorem fast_exists {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (n : ℕ) (t : Y) : ∃ m, dist (hv.approx m t) (v t) < error n := by
  have h := (Metric.tendsto_atTop.mp (hv.tendsto_approx t)) (error n) (error_pos n)
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm m le_rfl⟩

private def index {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (n : ℕ) (t : Y) : ℕ := Nat.find (fast_exists hv n t)

private def approximation {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (n : ℕ) (t : Y) : Lp V 2 μ := hv.approx (index hv n t) t

omit [CompleteSpace V] [SecondCountableTopology V] in
private theorem approximation_dist {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (n : ℕ) (t : Y) : dist (approximation hv n t) (v t) < error n :=
  Nat.find_spec (fast_exists hv n t)

omit [CompleteSpace V] in
private theorem approximation_joint {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (n : ℕ) : StronglyMeasurable (fun p : Y × X => approximation hv n p.1 p.2) := by
  borelize V
  borelize ↥(Lp V 2 μ)
  have hpred (m : ℕ) : MeasurableSet
      {p : Y × X | dist (hv.approx m p.1) (v p.1) < error n} := by
    simp only [dist_eq_norm]
    exact measurableSet_lt
      ((((hv.approx m).stronglyMeasurable.sub hv).norm).measurable.comp measurable_fst)
      measurable_const
  have hm := Measurable.find
    (fun m => (simple_joint (hv.approx m)).measurable) hpred
    (fun p : Y × X => fast_exists hv n p.1)
  exact hm.stronglyMeasurable

/-- The constructed raw representative, selected from jointly measurable
fast simple approximations rather than from each `Lp` class separately. -/
def raw {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v) (t : Y) (x : X) : V :=
  limUnder atTop (fun n => approximation hv n t x)

theorem stronglyMeasurable_raw {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun p : Y × X => raw hv p.1 p.2) :=
  StronglyMeasurable.limUnder (fun n => approximation_joint hv n)

omit [CompleteSpace V] [SecondCountableTopology V] in
private theorem approximation_tendsto {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v)
    (t : Y) : Tendsto (fun n => approximation hv n t) atTop (𝓝 (v t)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (approximation_dist hv n t).le)
    error_tendsto

omit [SecondCountableTopology V] in
private theorem approximation_ae_tendsto {v : Y → Lp V 2 μ}
    (hv : StronglyMeasurable v) (t : Y) :
    ∀ᵐ x ∂μ, Tendsto (fun n => approximation hv n t x) atTop (𝓝 (raw hv t x)) := by
  have hsum : (∑' n, ENNReal.ofReal (4 * error n)) ≠ ⊤ :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4).tsum_ofReal_ne_top
  have hc : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((fun x => approximation hv n t x) - fun x => approximation hv m t x) 2 μ <
        ENNReal.ofReal (4 * error N) := by
    intro N n m hn hm
    have hd : dist (approximation hv n t) (approximation hv m t) < 4 * error N := by
      calc
        _ ≤ dist (approximation hv n t) (v t) + dist (v t) (approximation hv m t) :=
          dist_triangle _ _ _
        _ < error n + error m := by
          rw [dist_comm (v t)]
          exact add_lt_add (approximation_dist hv n t) (approximation_dist hv m t)
        _ ≤ 2 * error N := by
          have h₁ := error_antitone hn
          have h₂ := error_antitone hm
          linarith
        _ < _ := by nlinarith [error_pos N]
    have he : eLpNorm
        ((fun x => approximation hv n t x) - fun x => approximation hv m t x) 2 μ =
        ENNReal.ofReal (dist (approximation hv n t) (approximation hv m t)) := by
      rw [dist_eq_norm, ofReal_norm, Lp.enorm_def]
      exact (eLpNorm_congr_ae (Lp.coeFn_sub _ _)).symm
    rw [he]
    exact ENNReal.ofReal_lt_ofReal_iff (by nlinarith [error_pos N]) |>.mpr hd
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun n => Lp.aestronglyMeasurable (approximation hv n t)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hsum hc
  filter_upwards [hae] with x hx
  obtain ⟨w, hw⟩ := hx
  simpa only [raw, hw.limUnder_eq] using hw

omit [SecondCountableTopology V] in
/-- Each parameter section is a representative of the original `Lp`
class. This holds for every parameter, not merely almost every parameter. -/
theorem raw_ae {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v) (t : Y) :
    raw hv t =ᵐ[μ] v t := by
  have hi := tendstoInMeasure_of_tendsto_Lp (approximation_tendsto hv t)
  obtain ⟨σ, hσ, hae⟩ := hi.exists_seq_tendsto_ae
  filter_upwards [approximation_ae_tendsto hv t, hae] with x hx hy
  exact tendsto_nhds_unique (hx.comp hσ.tendsto_atTop) hy

/-- Actual construction of a jointly strongly measurable representative
of a strongly measurable curve of spatial L2 classes. -/
theorem exists_joint {v : Y → Lp V 2 μ} (hv : StronglyMeasurable v) :
    ∃ w : Y → X → V, StronglyMeasurable (Function.uncurry w) ∧ ∀ t, w t =ᵐ[μ] v t :=
  ⟨raw hv, stronglyMeasurable_raw hv, raw_ae hv⟩

end
end YangMillsUniqueness.JointLpRepresentative
