module

public import CoreLean.WilsonLoop.Core.ParameterFieldReal
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedTripleSetLinearisingJoint
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic

/-!
# The linearising map on all forms is real

The map `𝖣` of Core `def:operator-triple` is read, in the gradients of Supplement
`prop:two-run-gradients`, at a form on the whole lattice.  This file shows that it is the only
solution of its equation in the ball of radius `a₃` there, and that it has values in `𝔤` at the
forms with values in `𝔤`.

## Main statements

* `ParameterFamilies.eq_linearise_of_row_bounds`: the uniqueness.
* `ParameterFamilies.linearise_mem_lie_of_row_bounds`: the reality of `𝖣`.
* `TwoRunStep.exists_unshiftB_mem_lie`: the field `T^B(A')` of run B has values in `𝔤`.

## Implementation notes

`linearise_mem_lie` is the reality at the forms supported in `Z`, from the fixed points of a triple.
Here the form is free outside `Z(σ)`, as the argument `A'` of Supplement `prop:two-run-gradients`.
The argument is the same: `𝖣(tX)` is Hermitian for small `t` by uniqueness, and so for all
`t ∈ [0, 1]` by analyticity.

## References

* Core `eq:linearising-equation`, `def:operator-triple`, `prop:triple-fixed-points`,
  `lem:real-walk-families`(ii).
* Supplement `prop:two-run-gradients`, `lem:two-run-linearising`.
-/

public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} {ε C₂ C₃ C_Q C_K β B θ : ℝ}

local notation "Fine" => Form1 N (SequenceAverages.N0 T)
local notation "u[" A "]" => landauValueNorm (S := T) (fun _ ↦ 1) (-1) A

/-- **Uniqueness of the linearising map on all forms** (Core `eq:linearising-equation`,
`prop:triple-fixed-points`): at a form `X` with values in `𝔤ᶜ` and norm at most `a₃`, a solution of
`ν = 𝖢(X - Hν)` with values in `𝔤ᶜ` and norm at most `a₃` is `𝖣(X)`.  The hypotheses on the rows of
`𝖢`, the operators and the radius are those of `analyticAt_linearise_of_row_bounds`. -/
theorem eq_linearise_of_row_bounds (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine} (hXl : ∀ μ x, X μ x ∈ G.lieC)
    (hX : u[X] ≤ E.a₃) {η : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat}
    (hη : ∀ c, η c ∈ G.lieC)
    (hle : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η ≤ E.a₃)
    (heq : η = retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U
      (X - ((E.operators Yc σ s Φ).H η).val)) :
    η = E.linearise Yc σ s Φ X := by
  have ha : 0 ≤ E.a₃ := (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _).trans hle
  obtain ⟨D, hD⟩ := retainedTripleSet_linearising_joint_ambient (E := ℂ) hG (ZSigma E.hD m n Yc σ)
    (fun _ ↦ Φ.U) (fun _ ↦ E.operators Yc σ s Φ) 0 hε hC₂ hC₃ hB hθ E.two_mul_L_le
    (fun _ ↦ analyticAt_const) (.of_forall fun _ ↦ ⟨hrow, hop, hlie⟩)
    (fun A hA ↦ (retainedTripleSet_remainder_scaled_bounds _ Φ.U hC₂ hC₃ E.two_mul_L_le hrow A
      hA).1.comp_of_eq analyticAt_snd rfl) ha hrad hsmall
  have huniq := (hD X hX).2.2.2.2 hXl
  have hproj : (retainedLieProjection (S := T) hG X).val = X :=
    congrArg Subtype.val (retainedLieProjection_self (S := T) hG ⟨X, hXl⟩)
  refine (linearise_eq_of_unique hη hle (by rwa [hproj]) fun ν' h₁ h₂ h₃ ↦ ?_).symm
  rw [hproj] at h₃
  exact (huniq ν' h₁ h₂ h₃).trans (huniq η hη hle heq).symm

/-- **The linearising map on all forms is real** (Core `prop:triple-fixed-points`, uniqueness;
Supplement `prop:two-run-gradients`): for real operators and real averages on the rows of `Z(σ)`,
`𝖣(X)` has values in `𝔤` for a form `X` with values in `𝔤` and norm less than `a₃`.  The other
hypotheses are those of `analyticAt_linearise_of_row_bounds`. -/
theorem linearise_mem_lie_of_row_bounds (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1)
    (hreal : IsRealOperators (E.operators Yc σ s Φ))
    (hav : ∀ c : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      IsRealRemainderAt T Φ.U c.val)
    {X : Fine} (hX : ∀ μ x, X μ x ∈ G.lie) (hle : u[X] < E.a₃)
    (c : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ)) :
    E.linearise Yc σ s Φ X c ∈ G.lie := by
  have hXl (t : ℝ) (μ x) : ((t : ℂ) • X) μ x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hX μ x))
  have hu {t : ℝ} (ht : |t| ≤ 1) : u[(t : ℂ) • X] < E.a₃ := by
    rw [← retainedLinearisingFineScale_norm] at hle ⊢
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hle
  have hproj (t : ℝ) : (retainedLieProjection (S := T) hG ((t : ℂ) • X)).val = (t : ℂ) • X :=
    congrArg Subtype.val (retainedLieProjection_self (S := T) hG ⟨_, hXl t⟩)
  have hsol {t : ℝ} (ht : |t| ≤ 1) := analyticAt_linearise_of_row_bounds hε hC₂ hC₃ hB hθ hrow hop
    hlie hrad hsmall (X := (t : ℂ) • X) (by rw [hproj]; exact hu ht)
  have heq {t : ℝ} (ht : |t| ≤ 1) := linearise_eq_remainder_unshift_of_row_bounds hε hC₂ hC₃ hB hθ
    hrow hop hlie hrad hsmall (hXl t) (hu ht).le
  have hbd {t : ℝ} (ht : |t| ≤ 1) : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
      (E.linearise Yc σ s Φ ((t : ℂ) • X)) ≤ E.a₃ := by
    have h₁ := (hsol ht).2
    have h₂ := (hu ht).le
    have h₀ : 0 ≤ u[(t : ℂ) • X] := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
    rw [hproj] at h₁
    refine h₁.trans ?_
    have hK : 0 ≤ 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h₂ hK]
  let f : ℝ → (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) :=
    fun t ↦ E.linearise Yc σ s Φ ((t : ℂ) • X)
  have han : AnalyticOnNhd ℝ f (Set.Icc 0 1) := fun t ht ↦
    AnalyticAt.comp (g := E.linearise Yc σ s Φ) (f := fun t : ℝ ↦ (t : ℂ) • X)
      ((hsol (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)).1.restrictScalars (𝕜 := ℝ))
      ((Complex.ofRealCLM.analyticAt t).smul analyticAt_const)
  have hstar : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ selfAdjoint.submodule ℝ
      (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) := by
    have huniq {t : ℝ} (ht : |t| ≤ 1) {η : retainedTripleSetRows _ → Mat} :=
      eq_linearise_of_row_bounds hε hC₂ hC₃ hB hθ hrow hop hlie hrad hsmall (hXl t) (hu ht).le
        (η := η)
    have h₀ : f 0 = 0 := by
      refine (huniq (η := 0) (by simp) (fun _ ↦ G.lie_subset_lieC G.zero_mem_lie) ?_ ?_).symm
      · exact (layerNorm_zero' _ _).trans_le ((retainedTripleSetLayerNorm_nonneg _ _
          (fun _ ↦ zero_le_one) _).trans (hbd (t := 0) (by simp)))
      · have h : ((0 : ℝ) : ℂ) • X - ((E.operators Yc σ s Φ).H 0).val = 0 := by simp
        rw [h]
        funext c
        simp [retainedTripleSetRemainder, RemainderLink.Cseq_zero]
    have hlim : Tendsto (fun t : ℝ ↦ E.unshift Yc σ s Φ ((t : ℂ) • X)) (𝓝 0) (𝓝 0) := by
      have hH : Continuous (E.operators Yc σ s Φ).H := LinearMap.continuous_of_finiteDimensional _
      have hc : ContinuousAt (fun t : ℝ ↦ E.unshift Yc σ s Φ ((t : ℂ) • X)) 0 :=
        ((Complex.continuous_ofReal.smul continuous_const).continuousAt).sub
          (continuous_subtype_val.continuousAt.comp
            (hH.continuousAt.comp (han 0 (by simp)).continuousAt))
      have h : E.unshift Yc σ s Φ (((0 : ℝ) : ℂ) • X) = 0 := by
        rw [unshift, show E.linearise Yc σ s Φ (((0 : ℝ) : ℂ) • X) = 0 from h₀]
        simp
      rwa [ContinuousAt, h] at hc
    filter_upwards [hlim.eventually (eventually_all.2 fun c ↦ (hav c).remainder_star),
      Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht'
    have ht₁ : |t| ≤ 1 := by simpa using (Metric.mem_ball.1 ht').le
    have hL := E.linearise_mem_lieC Yc σ s Φ ((t : ℂ) • X)
    refine huniq ht₁ (fun c ↦ G.conjTranspose_mem_lieC (hL c))
      ((retainedTripleSetLayerNorm_star _ _).trans_le (hbd ht₁)) ?_
    have hsX : (t : ℂ) • X - ((E.operators Yc σ s Φ).H (star (f t))).val =
        star (E.unshift Yc σ s Φ ((t : ℂ) • X)) := by
      have hsA : star X = X := funext₂ fun μ x ↦ (hX μ x).1
      simp only [unshift, star_sub, star_smul, hsA, hreal.lift_star hL, Complex.star_def,
        Complex.conj_ofReal, f]
    rw [hsX]
    funext c
    rw [Pi.star_apply, show f t c = _ from congrFun (heq ht₁) c]
    simp only [retainedTripleSetRemainder, star_smul, ht c]
    simp
  have hmem := han.mapsTo_of_eventually_mem isPreconnected_Icc (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (isClosed_eq continuous_star continuous_id) hstar (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have h₁ : f 1 = E.linearise Yc σ s Φ X := by simp [f]
  rw [h₁] at hmem
  exact GaugeGroup.mem_lie_iff.2 ⟨E.linearise_mem_lieC Yc σ s Φ X c, congrFun hmem c⟩

end ParameterFamilies

namespace TwoRunStep

variable {ν : TwoRunNumbers}

variable (hG ν) in
/-- **The field `T^B(A')` of run B is real** (Supplement `prop:two-run-gradients`,
`lem:two-run-linearising`): for `α ≤ c`, at real parameters, for a form `A'` with values in `𝔤` and
`‖A'‖_{∞,(-1)} < a₃`.  The form is free outside `Z(σ)`. -/
theorem exists_unshiftB_mem_lie (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃ →
        ∀ μ x, T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lie := by
  obtain ⟨c, hc, H⟩ := exists_isRealRemainderAt_quadB hG ν
  obtain ⟨_, ε, C₂, C₃, _, _, hε, hC₂, hC₃, -, -, hrow, hfor⟩ := hν.out
  refine ⟨c, hc, fun T hT Yc σ s hs him A' hA' hle μ x ↦ ?_⟩
  have num := T.numB
  have hdef := hs.isDefinedAtB
  have hreal := T.opsRealB Yc σ s hs him
  obtain ⟨hb, hlie⟩ := hrow T.famB Yc σ s T.quadB num.L_eq T.termsB.three_le
    (num.ccube_eq ▸ hfor.ccube_mem) hdef
  have hrad := hfor.a₃_lt
  have hsmall := hfor.two_mul_a₃_le
  rw [← num.a₃_eq] at hle hrad hsmall
  rw [← num.L_eq] at hrad hsmall
  exact hG.sub_mem (hA' μ x) (hreal.lift _ (ParameterFamilies.linearise_mem_lie_of_row_bounds
    hε hC₂ hC₃ hfor.one_le_Bs ν.θ_pos.le hb (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1) hrad hsmall ⟨hreal.lift, hreal.lift₀, hreal.green⟩
    (fun b ↦ H T hT Yc σ s hs b.val b.prop) hA' hle) μ x)

end TwoRunStep

end CoreLean.WilsonLoop
