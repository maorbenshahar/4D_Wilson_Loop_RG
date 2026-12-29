module

public import CoreLean.WilsonLoop.Core.MembershipChainExterior
public import CoreLean.WilsonLoop.Core.ChangeOfBackground

/-!
# The sites of the boxes and of the inner region

## Main statements

* `ChainEstimates.box` gives the site estimates on `K'₂`, with the smaller
  bound on the forms needed on the overlap.
* `ChainEstimates.inner` and `ChainEstimates.inner_forms` add the curl of the
  move to the transported forms of the last test on `𝒲₂`.

## Implementation notes

The box field in Core `prop:third-pair`(iii) has ordinary differences.
We change the background before applying (E3). The five numbers on `𝒲₂`
use the full domain of the Hölder pair, with its first site in the layer.

## References

Core `prop:membership-chain`(b),(c), `eq:excess-room`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
  {X D O B W Z K Y : Finset (Site C.size)} {x : Site C.size}
  {i j n m l : ℕ} {Cα : ℝ}
  {Ω : ℕ → Finset (Site C.size)} {θb : ℝ} {H : SecondEntryForms N C.size}

namespace ChainEstimates

variable (E : ChainEstimates P X D O B W Z K)

/-- The margin is at most half of the smaller factor in
Core `prop:membership-chain`. -/
theorem margin_le {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1 / 4) (ρ : EvaluationRadii)
    (j i : ℕ) : layerMargin β ρ.θ ≤ ρ.θ * layerFactor β j i / 2 := by
  have h : β ≤ layerFactor β j i := by linarith [one_sub_le_layerFactor hb j i]
  exact (min_le_left _ _).trans (by linarith [mul_le_mul_of_nonneg_left h ρ.θ_pos.le])

/-- The arithmetic of (b), also at the index below the layer for (E2).
The factor two allows for the change of background in (E3). -/
theorem box_room (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (he : 0 ≤ E.eh) (hc : 0 ≤ E.C₃₂ * E.eh)
    (hroom : C.spacing i / C.spacing E.h * E.eh ≤
      ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ i) (j : ℕ) :
    C.spacing i / C.spacing E.h * (E.C₃₂ * E.eh) ≤ (ρ.scaledBounds P.β j).plaq i ∧
    2 * (C.spacing i / C.spacing E.h * (E.C₃₂ * E.eh)) ≤ (ρ.scaledBounds P.β j).form i ∧
    C.spacing i / C.spacing E.h * (E.C₃₂ * E.eh) ≤
      layerMargin P.β ρ.θ * (ρ.ρ₀ i / ρ.CJ) / 6 := by
  have hq := div_nonneg (C.spacing_pos i).le (C.spacing_pos E.h).le
  have hκ := layerMargin_nonneg P.β_pos.le P.β_lt_one.le ρ.θ_pos.le ρ.θ_lt_one.le
  obtain ⟨p, f, s⟩ := EvaluationRadii.excessRoom_bounds (w := 1) hα hρ
    (le_max_right E.C₂₉ E.C₃₂) (mul_nonneg hq he) (by rw [mul_left_comm]; exact mul_nonneg hq hc)
    (by simpa using hκ) (by simpa using hroom)
  have hm := margin_le P.β_pos.le hβ ρ j i
  simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy, LayerBounds.explicit_plaq,
    LayerBounds.explicit_form]
  exact ⟨by linarith only [p, mul_nonneg hq hc, mul_le_mul_of_nonneg_right hm (ρ.ρ₀_pos i).le],
    by linarith only [f, mul_nonneg hq hc, mul_le_mul_of_nonneg_right hm (ρ.ρ₁_pos i).le],
    by linarith only [s]⟩

/-- **The sites (b)** of Core `prop:membership-chain`. Plaquettes, fields and
differences are on `X`, while the forms have domain `Z = X''`. Only bonds out
of the site itself need the formula for the box gauge field. -/
theorem box (hx : x ∈ B) (hxK : x ∈ K) (hK : ∀ μ, x + unit _ μ ∈ X → x + unit _ μ ∈ K)
    (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (hi : i ≤ E.h) (he : 0 ≤ E.eh)
    (hsmall : ∀ μ, C.spacing E.h * ‖E.boxField μ x‖ ≤ 1 / 32)
    (hroom : C.spacing i / C.spacing E.h * E.eh ≤
      ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ i) (j : ℕ) :
    (∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs ((plaq E.V μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β j).plaq i * (C.spacing 0 / C.spacing i) ^ 2 ∧
      hs ((plaq E.R μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β j).plaq i * (C.spacing 0 / C.spacing i) ^ 2) ∧
    IsFieldOfSizeOn C.toScales E.V X {x} i ((ρ.scaledBounds P.β j).form i) E.A ∧
    E.F.IsOfSizeOn E.V Z {x} i P.βd (layerMargin P.β ρ.θ * (ρ.ρ₀ i / ρ.CJ) / 6) := by
  have hh := C.spacing_pos E.h
  have ha := C.spacing_pos i
  have hc := (unitNorm_nonneg hh.le).trans (E.box_form x hx)
  obtain ⟨bp, bf, bs⟩ := E.box_room hβ hα hρ he hc hroom j
  have hb := (chain_plaq_scale hi hc (S := C.toScales)).trans
    (mul_le_mul_of_nonneg_right bp (sq_nonneg _))
  refine ⟨fun μ ν hne hp ↦ ⟨(E.box_plaq x hx μ ν hne hp).trans hb,
    (E.box_pair x hx μ ν hne hp).trans hb⟩, ?_,
    (((E.box_size.mono subset_rfl (singleton_subset_iff.mpr hx)).of_scale_le_linear
      hi hc P.βd_pos.le).mono_const bs)⟩
  have hv := unitNorm_expMul_le (c := E.A) (IsGField.one (G := G))
    (C.spacing_monotone E.h.zero_le) le_rfl hsmall
  have ha' := hv.trans (show _ ≤ 2 * (E.C₃₂ * E.eh) by
    linarith only [E.box_form x hx, hc])
  have ht := (unitNorm_le_div_mul ha.le hh (C.spacing_monotone hi)).trans
    (mul_le_mul_of_nonneg_left ha' (div_nonneg ha.le hh.le))
  rw [mul_left_comm] at ht
  constructor
  · rintro ⟨μ, y⟩ _ hy
    obtain rfl : y = x := mem_singleton.mp hy
    exact (mul_norm_le_unitNorm ha.le μ).trans (ht.trans bf)
  · intro y hy μ ν hp
    obtain rfl := mem_singleton.mp hy
    rw [Dfw_congr _ E.box_eq _ _ hxK (hK μ (plaqCorners_subset_iff.mp hp).2.1)]
    exact (sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans (ht.trans bf)

/-- The forms on `X' = X ∩ 𝒲₂` in Core `prop:membership-chain`. -/
def innerForms (H : SecondEntryForms N C.size) : SecondEntryForms N C.size :=
  H.gauge (fun z ↦ E.w z) + SecondEntryForms.ofMove (C.spacing 0) P.setting.hG E.V E.V E.A

/-- The current identity of `prop:third-pair`(v) in divergence form, on
all interior bonds of `W`. -/
theorem inner_forms (hGc : G.carrier ≤ G.complexified) (hWX : W ⊆ X) (hj : j ≤ C.k)
    (hh : HasLayerCurrent P Ω j W (ρ.scaledBy P.β j θb) E.last H) :
    (E.innerForms H).IsFormOf G (C.spacing 0) E.V W fun b ↦ E.J b.1.1 b.1.2 := by
  have hU : ∀ b ∈ bondsIn W, E.V b.1 b.2 ∈ G.complexified :=
    fun b _ ↦ hGc (E.real b.1 b.2)
  have h := (hh.gauge hj E.inside).1.add P.setting.hG
    (SecondEntryForms.isFormOf_ofMove (C.spacing 0) P.setting.hG hU hU
      (fun b hb ↦ E.complex b (bondsIn_mono hWX hb)))
  refine { h with eq := fun b hb ↦ ?_ }
  unfold innerForms
  rw [← h.eq b hb]
  simp only [Pi.add_apply, E.current_eq b hb,
    current_congr_of_eqOnBondsIn _ P.setting.hG (E.rep.mono hWX) hb]
  abel

private theorem curl_size (hx : x ∈ W) :
    (SecondEntryForms.ofMove (C.spacing 0) P.setting.hG E.V E.V E.A).IsOfSizeOn
      E.V W {x} (E.old x) P.βd (2 * (E.C₃₂ * E.ew (E.old x))) := by
  have ha := C.spacing_pos (E.old x)
  have hn := E.inner_bound x hx
  have hr := (unitNorm_nonneg ha.le).trans hn
  constructor
  · intro y hy μ ν _
    obtain rfl := mem_singleton.mp hy
    rw [SecondEntryForms.ofMove_K, D1, two_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add ((sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans hn)
      ((sq_mul_norm_gradU_le_unitNorm ha.le (ν, μ)).trans hn)
  · rintro ⟨μ, ν⟩ y z π hy hz hπ _ hd _
    obtain rfl := mem_singleton.mp hy
    have h (k : Fin 4 × Fin 4) := (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun l ↦ Ad (E.V.hol π) (gradU (C.spacing 0) E.V E.A l z) -
        gradU (C.spacing 0) E.V E.A l y) k) (sq_nonneg _)).trans (E.modulus y hx z hz π hπ hd)
    simp only [SecondEntryForms.ofMove_K, D1, Ad_sub]
    rw [sub_sub_sub_comm, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, two_mul, add_mul]
    exact add_le_add (h (μ, ν)) (h (ν, μ))
  · simp [SecondEntryForms.ofMove_ψ, hr]
  · exact HolderBoundOn.zero (by positivity)
  · rintro ⟨μ, y⟩ hb hy
    obtain rfl : y = x := mem_singleton.mp hy
    exact (E.remainder (μ, y) hb).trans (by dsimp; linarith)

/-- **The sites (c)** of Core `prop:membership-chain`. Both plaquettes and the
first differences use whole cells in `W`. The five bounds hold with the
intermediate radius γᵢ on every pair in `W` counted at the given site. -/
theorem inner (hj : j ≤ C.k) (hi : i ≤ j) (hx : x ∈ layerOf Ω j W i)
    (hl : i ≤ E.old x) (hβ : P.β ≤ 1 / 4) (hα : 1 ≤ Cα)
    (hρ : ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i) (hb : 0 ≤ θb) (hθ : θb ≤ ρ.θ)
    (he : 0 ≤ E.ew (E.old x))
    (hroom : C.spacing i / C.spacing (E.old x) * E.ew (E.old x) ≤
      (ρ.θ - θb) * ρ.excessRoom P.β E.C₂₉ E.C₃₂ Cα * ρ.ρ₀ i)
    (hp : HasLayerPlaquettes C Ω j W (ρ.scaledBy P.β j θb) E.last)
    (hh : HasLayerCurrent P Ω j W (ρ.scaledBy P.β j θb) E.last H) :
    (∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ W →
      hs ((plaq E.V μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β j).plaq i * (C.spacing 0 / C.spacing i) ^ 2 ∧
      hs ((plaq E.R μ ν x : Mat) - 1) ≤
        (ρ.scaledBounds P.β j).plaq i * (C.spacing 0 / C.spacing i) ^ 2) ∧
    IsFieldOfSizeOn C.toScales E.V W {x} i ((ρ.scaledBounds P.β j).form i) E.A ∧
    (E.innerForms H).IsOfSizeOn E.V W {x} i P.βd
      ((ρ.scaledBy P.β j (θb + (ρ.θ - θb) / 3)).size i) := by
  have hx' := layerOf_subset Ω j W i hx
  have ht := E.inner_bound x hx'
  have ha := C.spacing_pos i
  have hl' := C.spacing_pos (E.old x)
  have hq := div_nonneg ha.le hl'.le
  have hc := (unitNorm_nonneg hl'.le).trans ht
  have hκ := layerMargin_nonneg P.β_pos.le P.β_lt_one.le ρ.θ_pos.le ρ.θ_lt_one.le
  have hw := sub_nonneg.mpr hθ
  obtain ⟨p, f, s⟩ := EvaluationRadii.excessRoom_bounds hα hρ (le_max_right E.C₂₉ E.C₃₂)
    (mul_nonneg hq he) (by rw [mul_left_comm]; exact mul_nonneg hq hc)
    (mul_nonneg hκ hw) (by rwa [mul_comm _ (ρ.θ - θb)])
  have hk : layerMargin P.β ρ.θ ≤ layerFactor P.β j i := by
    have hc' := layerFactor_nonneg P.β_lt_one.le j i
    linarith [margin_le P.β_pos.le hβ ρ j i,
      mul_le_of_le_one_left hc' ρ.θ_lt_one.le]
  have hm := mul_le_mul_of_nonneg_right hk hw
  have hpos := mul_nonneg hq hc
  have hJ := zero_lt_one.trans_le ρ.one_le_CJ
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν hne hcell
    have hv := hp i hi x μ ν hne hcell hx
    rw [← hs_plaq_gauge_sub_one (u := fun z ↦ E.w z) (E.w x).2,
      plaq_congr_of_bondsIn E.inside hcell] at hv
    have hd := (E.inner_plaq x hx' μ ν hne hcell).trans
      (chain_plaq_scale (S := C.toScales) hl hc)
    have hle : C.spacing i / C.spacing (E.old x) * (E.C₃₂ * E.ew (E.old x)) +
        (ρ.scaledBy P.β j θb).plaq i ≤ (ρ.scaledBounds P.β j).plaq i := by
      simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy, LayerBounds.explicit_plaq]
      linarith only [p, hpos, mul_le_mul_of_nonneg_right hm (ρ.ρ₀_pos i).le]
    constructor
    · exact hv.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hpos).trans hle)
        (sq_nonneg _))
    · refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm)
        (hs_add_le _ _)).trans ((add_le_add hd hv).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · have hn := (unitNorm_le_div_mul ha.le hl' (C.spacing_monotone hl)).trans
      (mul_le_mul_of_nonneg_left ht hq)
    have hu : unitNorm E.V E.A (C.spacing i) x ≤ (ρ.scaledBounds P.β j).form i := by
      simp only [EvaluationRadii.scaledBounds, EvaluationRadii.scaledBy, LayerBounds.explicit_form]
      linarith only [hn, hpos, f, mul_le_mul_of_nonneg_right hm (ρ.ρ₁_pos i).le,
        mul_nonneg (mul_nonneg hb (layerFactor_nonneg P.β_lt_one.le j i)) (ρ.ρ₁_pos i).le]
    constructor
    · rintro ⟨μ, y⟩ _ hy
      obtain rfl : y = x := mem_singleton.mp hy
      exact (mul_norm_le_unitNorm ha.le μ).trans hu
    · intro y hy μ ν _
      obtain rfl := mem_singleton.mp hy
      exact (sq_mul_norm_gradU_le_unitNorm ha.le (μ, ν)).trans hu
  · have hv := ((hh.gauge hj E.inside).2 i hi).mono subset_rfl (singleton_subset_iff.mpr hx)
    have hd := (E.curl_size hx').of_scale_le_linear hl (by positivity) P.βd_pos.le
    refine (hv.add hd).mono_const ?_
    simp only [EvaluationRadii.scaledBy, LayerBounds.explicit_size_eq_mul_div]
    linarith only [s, mul_le_mul_of_nonneg_right hm (div_nonneg (ρ.ρ₀_pos i).le hJ.le)]

end ChainEstimates

end CoreLean.WilsonLoop
