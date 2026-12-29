module

public import CoreLean.WilsonLoop.Core.MembershipFreeEstimates
public import CoreLean.WilsonLoop.Core.TwistMembership

/-!
# The explicit conditions for a pair with a free field

## Main statements

* `IsLayerPairRep.membership_free` proves Core `cor:membership-free` with the specified
  triple of forms for the new second entry.
* `HasExplicitConditions.membership_free` and `PairOn.IsFormationFamily.membership_free`
  apply it to the free fields of `def:evaluation-pairs`(iv), pointwise and in families.

## Implementation notes

The parent may be any pair on the larger domain. Its label need only contain the target
label up to the target scale. All estimates use the layer of the first site, including
the two Hölder estimates for the second entry. The forms witnessing (E4) may vary
pointwise along the family.

## References

Core `def:local-divergence-form`, `def:pair-families`, `def:evaluation-pairs`,
`prop:membership-step`, `cor:membership-free`.
-/

@[expose] public section

open Finset Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G}
  {R : EvaluationRadii} {β₀ Cα c : ℝ} {Ω Ω' : ℕ → Finset (Site C.size)}
  {i j l m : ℕ} {X Y : Finset (Site C.size)} {V : SupportField G X} {U : SupportField G Y}
  {A B : Form1 N C.size} {E F : SecondEntryForms N C.size} {p q : PairOn N X}

/-- The five numbers of Core `cor:membership-free` gain at least two powers of
`a_l/a_i` for `l ≤ j < i`, including for pairs of sites in different layers. -/
theorem SecondEntryForms.IsOfSizeOn.freeField
    (h : F.IsOfSizeOn (V.extend 1).toConfig X X i P.βd (R.ρ₀ i / R.CJ))
    (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hl : l ≤ j) (hj : j < i) :
    F.IsOfSizeOn (V.extend 1).toConfig X X l P.βd ((R.scaledBounds P.β j).size l) := by
  have hCJ := zero_le_one.trans R.one_le_CJ
  have hv := hR.valid P.β_pos.le
  refine (h.of_scale_le (hl.trans hj.le) (div_nonneg (R.ρ₀_pos i).le hCJ)
    P.βd_pos.le).mono_const ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hCJ
  have hg : RadiusGrowth R.ρ₀ := hv.growth₀
  refine (hg.sq_spacing_div_mul_le (C := C) (R.ρ₀_pos l).le
    (by have := hR.le_L; omega) (hl.trans_lt hj)).trans (mul_le_mul_of_nonneg_right ?_
      (R.ρ₀_pos l).le)
  have hs := (layer_sum_le R.half_le_θ R.θ_lt_one.le P.β_pos.le hR.β_le hl le_rfl).2
  exact (le_add_of_nonneg_right (by have := R.θ_pos; have := P.β_pos; positivity)).trans hs

private theorem freeField_layer
    (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hl : l ≤ j) (hj : j < i)
    (hlm : l ≤ m) (hm : m ≤ i)
    (h : IsLayerPairRep C G P.βd P.Br Ω' i (R.plusBounds P.β i) p V B E)
    (he : ∀ b, q.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * p.U b)
    (hA : IsFieldOfSize C.toScales (V.extend 1).toConfig X i (R.ρ₂ i) A)
    (hF : F.IsOfSizeOn (V.extend 1).toConfig X X i P.βd (R.ρ₀ i / R.CJ)) :
    HasLayerBoundsOn C P.βd (layerOf Ω' i X m) l (R.scaledBounds P.β j) q V
      (movedForm (C.spacing 0) A B) F := by
  have hV : LatticeKappa.IsGField G (V.extend 1).toConfig := fun μ x ↦ (V.extend 1 μ x).2
  have hq : EqOnBondsIn X q.toConfig (expMul (C.spacing 0) A p.toConfig) := by
    intro b hb
    rw [PairOn.toConfig_of_mem q hb, he, expMul, PairOn.toConfig_of_mem p hb, mul_smul]
  have h₀ := C.spacing_pos 0
  have hml := C.spacing_pos m
  have hll := C.spacing_pos l
  have hi := C.spacing_pos i
  have hli := hl.trans hj.le
  have ha := hA.of_scale_le hli
  rw [inv_pow, ← C.spacing_div_spacing_eq_inv_pow hli] at ha
  have hr : C.spacing l / C.spacing i * R.ρ₂ i ≤ 1 / 512 :=
    (mul_le_of_le_one_left (R.ρ₂_pos i).le ((div_le_one hi).2
      (C.spacing_monotone hli))).trans (((hR.factorField i).ρ₂_le le_rfl).trans (by norm_num))
  have hd := layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le i m
  have hd₀ := R.nonnegUpTo_plusBounds P.β_pos.le P.β_lt_one.le m hm
  have hratio : C.spacing l / C.spacing m ≤ 1 :=
    (div_le_one hml).2 (C.spacing_monotone hlm)
  have hb := (h.hasLayerBoundsOn hm).field.of_scale_le hlm
  have hs : C.spacing l / C.spacing m * (R.plusBounds P.β i).form m ≤ 1 / 1024 :=
    (mul_le_of_le_one_left hd₀.2.2.2 hratio).trans
      ((mul_le_of_le_one_left (R.ρ₁_pos m).le hd).trans
        ((le_add_of_nonneg_left (R.ρ₀_pos m).le).trans (hR.small_radii m).2))
  let t := (C.spacing l / C.spacing m) ^ 2 * (R.plusBounds P.β i).plaq m
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hd₀.1
  have hsm : Real.sqrt N * t ≤ 1 / 512 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (hR.small_radii m).1
    exact (mul_le_of_le_one_left hd₀.1 (pow_le_one₀ (by positivity) hratio)).trans
      (mul_le_of_le_one_left (R.ρ₀_pos m).le hd)
  have hpl : (R.plusBounds P.β i).plaq m * (C.spacing 0 / C.spacing m) ^ 2 =
      t * (C.spacing 0 / C.spacing l) ^ 2 := by
    dsimp only [t]
    field_simp
  obtain ⟨hp, hf⟩ := hR.freeField_bounds P.β_pos.le hl hj hlm
  refine {
    plaq_le := fun x hx μ ν hne hc ↦ ?_
    plaq_pair_le := fun x hx μ ν hne hc ↦ ?_
    field := (hb.movedForm hV ha hs (hr.trans (by norm_num))).mono_const hf
    size := (hF.freeField hR hl hj).mono Subset.rfl (layerOf_subset _ _ _ _) }
  · have hr₀ := R.ρ₂_pos i
    exact (h.plaq_le m hm x μ ν hne hc hx).trans (hpl.trans_le
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hp)
        (sq_nonneg _)))
  · rw [plaq_congr_of_bondsIn hq hc]
    exact (hb.hs_plaq_move_le hV h.toConfig_eq ha (hs.trans (by norm_num)) hr hx hc ht hsm
      ((h.plaq_pair_le m hm x μ ν hne hc hx).trans_eq hpl)).trans
        (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {p' : PairOn N Y}

/-- **Core `cor:membership-free` with the prescribed forms**. The field `A` and
the five numbers of `F` are measured on all of `X` at scale `i`. In (E4) the new
triple is exactly `F`. The original second entry and its forms play no role. -/
theorem IsLayerPairRep.membership_free
    (h : IsLayerPairRep C G P.βd P.Br Ω' i (R.plusBounds P.β i) p' U B E)
    (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hi : i ≤ C.k) (hj : j < i)
    (hXY : X ⊆ Y) (hX : X ⊆ Ω 0) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)
    (he : ∀ b, q.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * (p'.restrict hXY).U b)
    (hm : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC)
    (hA : IsFieldOfSize C.toScales ((SupportField.restrict X (U.extend 1)).extend 1).toConfig
      X i (R.ρ₂ i) A)
    (hJ : ∀ b, q.J b ∈ G.lieC)
    (hform : F.IsFormOf G (C.spacing 0) ((SupportField.restrict X (U.extend 1)).extend 1).toConfig
      X q.J)
    (hF : F.IsOfSizeOn ((SupportField.restrict X (U.extend 1)).extend 1).toConfig
      X X i P.βd (R.ρ₀ i / R.CJ)) :
    IsLayerPairRep C G P.βd P.Br Ω j (R.scaledBounds P.β j) q
      (SupportField.restrict X (U.extend 1)) (movedForm (C.spacing 0) A B) F := by
  have hp := h.restrict hXY hi
  have bond (b) (hb : b ∈ bondsIn X) :
      expU ((I * C.spacing 0) • movedForm (C.spacing 0) A B b.1 b.2) =
          expU ((I * C.spacing 0) • A b.1 b.2) * expU ((I * C.spacing 0) • B b.1 b.2) ∧
        movedForm (C.spacing 0) A B b.1 b.2 ∈ G.lieC := by
    have hx := (mem_bondsIn.1 hb).1
    obtain ⟨m, _, hm', hx'⟩ := exists_mem_layerOf i.zero_le hx
      (hΩ 0 j.zero_le (hX hx))
    have hd := layerFactorPlus_le_one R.θ_pos.le R.θ_lt_one.le P.β_pos.le P.β_lt_one.le i m
    have hs : (R.plusBounds P.β i).form m ≤ 1 / 32 :=
      (mul_le_of_le_one_left (R.ρ₁_pos m).le hd).trans
        (by linarith [(hR.small_radii m).2, R.ρ₀_pos m])
    have hB := (mul_le_mul_of_nonneg_right (C.spacing_monotone m.zero_le)
      (norm_nonneg _)).trans ((hp.form_le m hm' b hb hx').trans hs)
    have hr := ((hR.factorField C.k).ρ₂_le hi).trans (by norm_num : (1 : ℝ) / 1024 ≤ 1 / 32)
    have hψ := RetainedSmallField.psi_bond P.setting.hG (C.spacing_pos 0)
      ((hA.spacing_zero_mul_norm_le b hb).trans hr) hB (hm b hb) (hp.form_mem b hb)
    exact ⟨hψ.1, hψ.2.1⟩
  have key l (hl : l ≤ j) : HasLayerBoundsOn C P.βd (layerOf Ω j X l) l
      (R.scaledBounds P.β j) q (SupportField.restrict X (U.extend 1))
      (movedForm (C.spacing 0) A B) F := by
    refine .of_forall_mem fun x hx ↦ ?_
    obtain ⟨m, hlm, hm, hx'⟩ := exists_mem_layerOf_of_subset Subset.rfl hj.le hΩ hl hx
    exact ⟨_, hx', freeField_layer hR hl hj hlm hm hp he hA hF⟩
  exact {
    toHasLayerGauges := hE2
    eq := fun b ↦ by rw [he, hp.eq, ← mul_assoc, (bond _ b.2).1]
    forms := hform
    J_mem := hJ
    plaq_le := fun l hl x μ ν hne hc hx ↦ (key l hl).plaq_le x hx μ ν hne hc
    plaq_pair_le := fun l hl x μ ν hne hc hx ↦ (key l hl).plaq_pair_le x hx μ ν hne hc
    size := fun l hl ↦ (key l hl).size
    form_mem := fun b hb ↦ (bond b hb).2
    form_le := fun l hl ↦ (key l hl).field.A_le
    grad_le := fun l hl ↦ (key l hl).field.grad_le }

/-- **Core `cor:membership-free`** over a general pair on `Y`, for the data of
`def:evaluation-pairs`(iv). Only the first two field numbers are needed. -/
theorem HasExplicitConditions.membership_free
    (h : HasExplicitConditions P Ω' (R.plusBounds P.β i) i p' U)
    (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hi : i ≤ C.k) (hj : j < i)
    (hXY : X ⊆ Y) (hX : X ⊆ Ω 0) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)
    (hf : (p'.restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) q A) :
    HasExplicitConditions P Ω (R.scaledBounds P.β j) j q
      (SupportField.restrict X (U.extend 1)) := by
  obtain ⟨_, _, hp⟩ := h
  obtain ⟨F, hform, hs⟩ := hf.size
  exact ⟨_, F, hp.membership_free hR hi hj hXY hX hΩ hE2 hf.U_eq hf.A_mem hf.field_size
    hf.J_mem hform hs⟩

variable {ι : Type*} [Finite ι] {D : FormationDomain ι}
  {φ : (ι → ℂ) → PairOn N Y} {χ : (ι → ℂ) → PairOn N X} {H : (ι → ℂ) → Form1 N C.size}

/-- **Core `cor:membership-free` along a family**. The free field and the new second
entry vary holomorphically and are real at real arguments. The (E4) forms need only exist
at each parameter, as in `def:evaluation-pairs`. -/
theorem PairOn.IsFormationFamily.membership_free (hφ : PairOn.IsFormationFamily G D φ)
    (hp : ∀ z ∈ D, HasExplicitConditions P Ω' (R.plusBounds P.β i) i (φ z) U)
    (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hi : i ≤ C.k) (hj : j < i)
    (hXY : X ⊆ Y) (hX : X ⊆ Ω 0) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)
    (hH : IsForm1Family G D H)
    (hJ : WilsonLoop.IsFormationFamily id {J : bondsIn X → Mat | ∀ b, J b ∈ G.lie} D
      fun z ↦ (χ z).J)
    (hf : ∀ z ∈ D, ((φ z).restrict hXY).IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict X (U.extend 1)) (χ z) (H z)) :
    PairOn.IsFormationFamily G D χ ∧
      ∀ z ∈ D, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (χ z)
        (SupportField.restrict X (U.extend 1)) := by
  refine ⟨?_, fun z hz ↦ (hp z hz).membership_free hR hi hj hXY hX hΩ hE2 (hf z hz)⟩
  have hm := (hφ.restrict hXY).move P.setting.hG (C.spacing 0) (A := H)
    hH.differentiableOn hH.mem_of_star_eq (ψ := fun _ ↦ 0) (differentiableOn_const _)
    (fun _ _ _ _ ↦ G.zero_mem_lie)
  have := Fintype.ofFinite ι
  have h : PairOn.IsFormationFamily G D fun z ↦
      ⟨(((φ z).restrict hXY).move (C.spacing 0) P.setting.hG (H z) 0).U, (χ z).J⟩ := by
    refine WilsonLoop.IsFormationFamily.of_analyticAt (fun z hz ↦ ?_)
      (fun z hz hr b ↦ ⟨(hm.mem_of_star_eq z hz hr b).1, hJ.mem_of_star_eq z hz hr b⟩)
    exact AnalyticAt.prod (analyticAt_pi_iff.2 fun b ↦
      PairOn.analyticAt_U (hm.analyticOnNhd z hz) b) (hJ.analyticOnNhd z hz)
  refine h.congr fun z hz ↦ ?_
  exact PairOn.ext (funext (hf z hz).U_eq) rfl

end CoreLean.WilsonLoop
