module

public import CoreLean.WilsonLoop.Proof.CarriedSup
public import CoreLean.WilsonLoop.Proof.DeviationPair

/-!
# The pointwise bound of a carried group — [WL] `prop:carried-sup`, `eq:carried-pointwise`

The three parts of [WL] `prop:one-carried` are joined into the three cases of the excess
`GenerationParams.excessFactor`, for the pair of insertions of a group on two tori, in the norm
`N(x, x') = max(‖x‖, ‖x'‖) + ρ ‖x - x'‖` (`pairNorm`, [WL] `eq:pair-norm`). One torus is the case of
two equal insertions and `ρ = 0`.

## Main definitions

* `pairSup` is the norm `𝒩` of [WL] `eq:pair-norm` of two functions on one set, in `ℝ≥0∞`.
* `CarriedPoints` collects the conditions on the points of the step `k + 1` and on the real pairs
  about which they lie, uniformly in the earlier steps and in the groups.

## Main statements

* `TermGroup.pairNorm_insertion_le_two_mul`: `eq:excess-covariant` for a pair of insertions.
* `TermGroup.pairNorm_insertion_le_excessFactor`: the three cases for a pair of insertions, and
  `TermGroup.norm_insertion_le_excessFactor` for one insertion.
* `TermGroup.iSup_pairNorm_insertion_le`: the supremum over the points of the step, and
  `TermGroup.iSup_enorm_insertion_le` for one insertion.
* `FullDressedLoopForm.IsFullyDressed.iSup_enorm_insertion_le`: the case of the insertion of a
  dressed loop, with its supremum `productionSup` at production.
* `DressedLoopForm.tsum_iSup_pairNorm_insertion_le`: the sum `eq:carried-sup` for pairs.
* `ParameterConstants.TubeSetting.carriedPoints_runBounds`: the comparison of the radii in
  `CarriedPoints` holds along the run.

## Implementation notes

The insertions on the two tori are two functions on the pairs of the same dependence set, as in
`PairOn.HolomorphicOn.pairNorm_le_of_carried`. The outer variables are zero, as in
`FullDressedLoopForm.IsFullyDressed.isCovariantInsertion`. The size at the step `k + 1` is the
supremum of the norm `N` of the two values at one point. It is at most the norm `𝒩` of the two
functions, which takes the suprema of the values and of the difference separately.

## References

[WL] `prop:one-carried`, `eq:excess-plain`, `eq:excess-covariant`, `prop:carried-sup`,
`eq:carried-pointwise`, `eq:carried-sup`, `lem:space-inclusion`, `eq:pair-norm`,
`lem:pair-norm`(iii), `prop:torus-consistency`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal TensorProduct NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The norm of a pair of functions on one set -/

section PairSup

variable {D E : Type*} [NormedAddCommGroup E] {ρ : ℝ≥0} {s : Set D} {f f' : D → E}

/-- The norm `𝒩(f, f') = max(sup_s ‖f‖, sup_s ‖f'‖) + ρ sup_s ‖f - f'‖` of two functions on one set
([WL] `eq:pair-norm`), in `ℝ≥0∞`. For bounded functions on two domains, `lp.pairNorm`. -/
def pairSup (ρ : ℝ≥0) (s : Set D) (f f' : D → E) : ℝ≥0∞ :=
  (⨆ x ∈ s, max ‖f x‖ₑ ‖f' x‖ₑ) + ρ * ⨆ x ∈ s, ‖f x - f' x‖ₑ

/-- For one function and `ρ = 0` the norm `𝒩` of [WL] `eq:pair-norm` is the supremum. -/
@[simp] theorem pairSup_zero_self (s : Set D) (f : D → E) :
    pairSup 0 s f f = ⨆ x ∈ s, ‖f x‖ₑ := by
  simp [pairSup]

/-- If the norm `𝒩` of [WL] `eq:pair-norm` is finite, it is `S + ρ δ` for a real bound `S` of both
functions and a real bound `δ` of their difference, also for `ρ = 0`. -/
theorem exists_bounds_of_pairSup_ne_top (h : pairSup ρ s f f' ≠ ∞) :
    ∃ S δ : ℝ, 0 ≤ S ∧ 0 ≤ δ ∧ (∀ x ∈ s, ‖f x‖ ≤ S ∧ ‖f' x‖ ≤ S ∧ ‖f x - f' x‖ ≤ δ) ∧
      ENNReal.ofReal (S + ρ * δ) = pairSup ρ s f f' := by
  have hS : (⨆ x ∈ s, max ‖f x‖ₑ ‖f' x‖ₑ) ≠ ∞ := (ENNReal.add_ne_top.1 h).1
  have hle {x} (hx : x ∈ s) : max ‖f x‖ₑ ‖f' x‖ₑ ≤ ⨆ x ∈ s, max ‖f x‖ₑ ‖f' x‖ₑ :=
    le_iSup₂ (f := fun x (_ : x ∈ s) ↦ max ‖f x‖ₑ ‖f' x‖ₑ) x hx
  have hδ : (⨆ x ∈ s, ‖f x - f' x‖ₑ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hS, hS⟩) (iSup₂_le fun x hx ↦ ?_)
    exact eNorm_sub_le.trans (add_le_add ((le_max_left _ _).trans (hle hx))
      ((le_max_right _ _).trans (hle hx)))
  have toReal {y : E} {a : ℝ≥0∞} (ha : a ≠ ∞) (hy : ‖y‖ₑ ≤ a) : ‖y‖ ≤ a.toReal := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono ha hy
  refine ⟨_, _, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, fun x hx ↦
    ⟨toReal hS ((le_max_left _ _).trans (hle hx)), toReal hS ((le_max_right _ _).trans (hle hx)),
      toReal hδ (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖f x - f' x‖ₑ) x hx)⟩, ?_⟩
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_mul ρ.coe_nonneg,
    ENNReal.ofReal_toReal hS, ENNReal.ofReal_toReal hδ, ENNReal.ofReal_coe_nnreal, pairSup]

end PairSup

/-- The excess factor of [WL] `eq:carried-pointwise` is positive if the radius factor is positive
from the generation `m₀` on. -/
theorem GenerationParams.excessFactor_pos (P : GenerationParams) {L m : ℕ} {ν σ δ : ℝ} (hL : 0 < L)
    (hr : generationThreshold L P.β₀ P.Kf ≤ m → 0 < carriedRadiusFactor L P.β₀ P.Kf m 1)
    (hcpl : 0 < P.cpl) (hδ : 0 ≤ δ) : 0 < P.excessFactor L ν m σ δ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have := P.mu_pos
  unfold excessFactor
  split_ifs with hm h
  · exact one_pos
  · exact mul_pos (hr (not_lt.1 hm)) (by positivity)
  · exact mul_pos (hr (not_lt.1 hm)) hcpl

variable {N k m : ℕ} {G : GaugeGroup N} {Λ β₀ Kf cG : ℝ} {C : CubeSystem} {κ : Type*}
  [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-! ### The three cases at one point -/

section Pointwise

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hk : k ≤ C.k}
  {W : TermGroup C γ hk} {V : GField G C.size} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {π : ∀ i, UnitaryRep G (d i)}
  {p q : PairOn N (W.2.dependenceSet (8 * C.M))} {A B : Form1 N C.size} {S δ : ℝ}
  {f f' : PairOn N (W.2.dependenceSet (8 * C.M)) →
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}

local notation "jW" => (Fin.val (Sigma.fst W) + 1)
local notation "XW" => InsertionGroup.dependenceSet (TaggedGroup.toInsertionGroup (Sigma.snd W))
  (8 * C.M)
local notation "aW" => DressedLoopBounds.stepRadius (bs jW)
local notation "δW" => TermGroup.carriedDiameter W Λ m
local notation "μc" => carriedCutoff C.M c.cF cG

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- A covariant insertion near the real orbit of `V` is holomorphic on the production neighbourhood
of `V` itself ([WL] `eq:production-space`). -/
theorem TermGroup.IsCovariantInsertion.holomorphicOn_productionNbhd
    (h : W.IsCovariantInsertion π c bs V f) :
    PairOn.HolomorphicOn G (W.productionNbhd c bs V) f := by
  simpa only [one_smul] using h.holomorphicOn 1

/-- **The covariant excess of a carried group on two tori** ([WL] `eq:excess-covariant` with
`lem:pair-norm`(iii)), for a pair of covariant insertions bounded by `S`, with difference bounded by
`δ`, near the background `V`. The pair `p` has the real background `V` as its first entry, and `q`
is a point with a reduced pair common to all covariant insertions (`TermGroup.HasReducedPair`, from
`eventually_termGroup_hasReducedPair` along the run). The carried curvature is assumed here
(expected from `eq:carried-smallness`). -/
theorem TermGroup.pairNorm_insertion_le_two_mul (ρ : ℝ≥0) (hG : G.LieInput)
    (hf : W.IsCovariantInsertion π c bs V f) (hf' : W.IsCovariantInsertion π c bs V f')
    (hb : ∀ y ∈ W.productionNbhd c bs V, ‖f y‖ ≤ S ∧ ‖f' y‖ ≤ S ∧ ‖f y - f' y‖ ≤ δ)
    (hΛ : 1 ≤ Λ) (ha : 0 < aW) (hcG : 0 < cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hm : generationThreshold C.L β₀ Kf ≤ m)
    (hp : CarriedStepBounds G C.toScales c.βd c.cF jW (carriedRadiusFactor C.L β₀ Kf m 1 * aW)
      (carriedRadiusFactor C.L β₀ Kf m 2 * aW) V.toConfig p B)
    (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2) (hδ : δW ≤ μc)
    (hred : W.HasReducedPair π c bs V q (carriedRadiusFactor C.L β₀ Kf m 1)
      (carriedRadiusFactor C.L β₀ Kf m 2) δW) :
    pairNorm ℂ ρ (f q, f' q) ≤ 2 * pairNorm ℂ ρ (f p, f' p) +
      carriedRadiusFactor C.L β₀ Kf m 1 * (40 * δW / μc + 13 * ((C.L : ℝ) ^ m)⁻¹) *
        Real.exp (c.ν * W.2.size / 8192) * (S + ρ * δ) := by
  obtain ⟨hr, hr₁, he, -⟩ := hp.radiusFactor_bounds ha hm
  have hlo := W.two_mul_mul_inv_pow_le_carriedDiameter hΛ m
  have hcF := c.cF_pos
  obtain ⟨hδ₀, hs⟩ : 0 < δW ∧ 0 < carriedRadiusFactor C.L β₀ Kf m 2 := by
    have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    exact ⟨lt_of_lt_of_le (by positivity) (W.inv_pow_le_carriedDiameter hΛ m),
      he.symm ▸ mul_pos hr (by positivity)⟩
  obtain ⟨hμ, hη, hη₁, hη₂, hη₃⟩ := carriedCutoff_tests (M := C.M)
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero C.eM C.L_pos.ne')) hcF hcG hr hδ₀ hs
    (by rw [he]; linarith only [mul_le_mul_of_nonneg_left hlo hr.le])
  obtain ⟨q', A', hq', hnorm⟩ := hred
  obtain ⟨_, -, hj, hJ⟩ := hp.size
  have hpn : p ∈ W.productionNbhd c bs V :=
    stepNbhd_mono (mul_le_of_le_one_left ha.le (by linarith only [hr₁])) hcF.le hp.mem_stepNbhd
  have key := PairOn.HolomorphicOn.pairNorm_le_of_carried (c := 2) ρ hG
    hf.holomorphicOn_productionNbhd hf'.holomorphicOn_productionNbhd hb ha hcG.le hcF.le hcurv
    hpn hpU
    (hJ.mono_const (hj.le.trans (by linarith only [mul_pos hs ha]))) hq'
    (by linarith only [mul_le_mul hr₁ (hδ.trans (min_le_left _ _)) hδ₀.le (by norm_num)])
    hη hη₁ hη₂ hη₃ zero_le_two (hnorm _ hf) (hnorm _ hf') (hnorm _ (hf.sub hf'))
  have hM : 0 ≤ S + ρ * δ := by
    have hS := (norm_nonneg _).trans (hb p hpn).1
    have hδ' := (norm_nonneg _).trans (hb p hpn).2.2
    positivity
  have hE := mul_le_mul_of_nonneg_right (four_mul_le_covariantExcess (L := C.L) m hr.le hδ₀.le
    hμ.le (by have := W.2.size_nonneg; have := c.ν_pos; positivity :
      0 ≤ c.ν * W.2.size / 8192)) hM
  linarith only [key, hE]

/-- **The pointwise bound of a carried group on two tori** ([WL] `prop:carried-sup`, "The real
points", with `prop:torus-consistency`(iii)): the three parts of `prop:one-carried` for a pair of
covariant insertions, in the norm `N` of `eq:pair-norm`, with the excess of
`GenerationParams.excessFactor`. Assumed here are
* `hb`, the bounds of the two insertions and of their difference on the production neighbourhood;
* `hq`, for the generations `m < m₀`, the same bounds at `q` (expected from
  `lem:space-inclusion`(ii));
* `hpq`, for `m ≥ m₀`, the bounds of `lem:space-inclusion`(iii) for the real pair `p` and for `q`,
  and for `δ_W ≤ μ_c` the reduced pair of `eq:reduced-datum`;
* `hcurv`, the carried curvature (expected from `eq:carried-smallness`). -/
theorem TermGroup.pairNorm_insertion_le_excessFactor (P : GenerationParams) (ρ : ℝ≥0)
    (hG : G.LieInput) (hf : W.IsCovariantInsertion π c bs V f)
    (hf' : W.IsCovariantInsertion π c bs V f')
    (hb : ∀ y ∈ W.productionNbhd c bs V, ‖f y‖ ≤ S ∧ ‖f' y‖ ≤ S ∧ ‖f y - f' y‖ ≤ δ)
    (hΛ : 1 ≤ Λ) (ha : 0 < aW) (hcG : 0 < cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hμ : P.μ = μc) (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hq : m < generationThreshold C.L P.β₀ P.Kf → ‖f q‖ ≤ S ∧ ‖f' q‖ ≤ S ∧ ‖f q - f' q‖ ≤ δ)
    (hpq : generationThreshold C.L P.β₀ P.Kf ≤ m →
      CarriedStepBounds G C.toScales c.βd c.cF jW (carriedRadiusFactor C.L P.β₀ P.Kf m 1 * aW)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2 * aW) V.toConfig p B ∧
      (∀ b, p.U b = V.toConfig b.1.1 b.1.2) ∧
      CarriedStepBounds G C.toScales c.βd c.cF jW (carriedRadiusFactor C.L P.β₀ P.Kf m 1 * aW)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2 * aW) V.toConfig q A ∧
      (δW ≤ μc → W.HasReducedPair π c bs V q (carriedRadiusFactor C.L P.β₀ P.Kf m 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2) δW)) :
    pairNorm ℂ ρ (f q, f' q) ≤ 2 * pairNorm ℂ ρ (f p, f' p) +
      P.excessFactor C.L c.ν m W.2.size δW * (S + ρ * δ) := by
  have h₀ : 0 ≤ pairNorm ℂ ρ (f p, f' p) := apply_nonneg _ _
  unfold GenerationParams.excessFactor
  split_ifs with hm hδ
  · obtain ⟨h₁, h₂, h₃⟩ := hq hm
    linarith only [h₀, pairNorm_le_add_mul (𝕜 := ℂ) ρ h₁ h₂ h₃]
  · obtain ⟨hp, hpU, -, hred⟩ := hpq (not_lt.1 hm)
    rw [hμ] at hδ ⊢
    have := TermGroup.pairNorm_insertion_le_two_mul ρ hG hf hf' hb hΛ ha hcG hcurv
      (not_lt.1 hm) hp hpU hδ (hred hδ)
    rwa [← mul_assoc]
  · obtain ⟨hp, hpU, hqb, -⟩ := hpq (not_lt.1 hm)
    obtain ⟨hr, hr₁, -, h₂⟩ := hp.radiusFactor_bounds ha (not_lt.1 hm)
    have hr' : carriedRadiusFactor C.L P.β₀ P.Kf m 1 ≤ 1 := by linarith only [hr₁]
    have hF := c.cF_pos
    obtain ⟨he, he₂, he₃⟩ := carriedPlainFactor_tests C.three_le_L hF hcG.le hr h₂
    obtain ⟨_, -, hj, hJ⟩ := hp.size
    have key := PairOn.HolomorphicOn.pairNorm_sub_le_of_carried ρ hG
      hf.holomorphicOn_productionNbhd hf'.holomorphicOn_productionNbhd hb ha hcG.le hF.le hcurv
      (stepNbhd_mono (mul_le_of_le_one_left ha.le hr') hF.le hp.mem_stepNbhd) hpU
      (hJ.mono_const hj.le) hqb hr' (hr.trans_le he) he he₂ he₃
    have h := map_add_le_add (pairNorm ℂ ρ) (f p, f' p) (f q - f p, f' q - f' p)
    rw [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel] at h
    rw [hcpl]
    linarith only [h, key, h₀]

/-- **The pointwise bound of a carried group** ([WL] `prop:carried-sup`, "The real points"): the
three parts of `prop:one-carried` for one covariant insertion, the case `f = f'`, `ρ = 0` of
`TermGroup.pairNorm_insertion_le_excessFactor`, with the same assumptions. -/
theorem TermGroup.norm_insertion_le_excessFactor (P : GenerationParams)
    (hG : G.LieInput) (hf : W.IsCovariantInsertion π c bs V f)
    (hb : ∀ y ∈ W.productionNbhd c bs V, ‖f y‖ ≤ S)
    (hΛ : 1 ≤ Λ) (ha : 0 < aW) (hcG : 0 < cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hμ : P.μ = μc) (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hq : m < generationThreshold C.L P.β₀ P.Kf → ‖f q‖ ≤ S)
    (hpq : generationThreshold C.L P.β₀ P.Kf ≤ m →
      CarriedStepBounds G C.toScales c.βd c.cF jW (carriedRadiusFactor C.L P.β₀ P.Kf m 1 * aW)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2 * aW) V.toConfig p B ∧
      (∀ b, p.U b = V.toConfig b.1.1 b.1.2) ∧
      CarriedStepBounds G C.toScales c.βd c.cF jW (carriedRadiusFactor C.L P.β₀ P.Kf m 1 * aW)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2 * aW) V.toConfig q A ∧
      (δW ≤ μc → W.HasReducedPair π c bs V q (carriedRadiusFactor C.L P.β₀ P.Kf m 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf m 2) δW)) :
    ‖f q‖ ≤ 2 * ‖f p‖ + P.excessFactor C.L c.ν m W.2.size δW * S := by
  have hz (x : PairOn N XW) : ‖f x - f x‖ ≤ 0 := by rw [sub_self, norm_zero]
  have h := TermGroup.pairNorm_insertion_le_excessFactor (δ := 0) P 0 hG hf hf
    (fun y hy ↦ ⟨hb y hy, hb y hy, hz y⟩) hΛ ha hcG hcurv hμ hcpl
    (fun hm ↦ ⟨hq hm, hq hm, hz q⟩) hpq
  simpa only [pairNorm_apply, max_self, NNReal.coe_zero, zero_mul, add_zero] using h

end Pointwise

/-! ### The suprema over the points of a step -/

/-- **The points of the step `k + 1` about its real backgrounds** ([WL] `lem:space-inclusion`(iii),
before the change of scale): `ℛ` is a set of real backgrounds `V` with their pairs `(V, J)`, and
every point of `Q` lies in the neighbourhood `eq:space-of-step` of the step `k + 1` about one of
them, with the radius `K_𝖿 𝖺_{k+1}`. The conditions concern the points and the steps `1 ≤ j ≤ k`
only, and no group. -/
structure CarriedPoints (G : GaugeGroup N) (S : Scales) (β₀ Kf cG : ℝ)
    (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (k : ℕ)
    (ℛ : Set (GField G S.size × PairOn N (univ : Finset (Site S.size))))
    (Q : Set (PairOn N (univ : Finset (Site S.size)))) : Prop where
  /-- The first entry of a real pair is its background. -/
  real_eq : ∀ r ∈ ℛ, ∀ b, r.2.U b = r.1.toConfig b.1.1 b.1.2
  /-- The real pairs are points of the step `k + 1` about their backgrounds. -/
  real_mem : ∀ r ∈ ℛ, r.2 ∈ stepNbhd G S c.βd c.cF (k + 1) (Kf * (bs (k + 1)).stepRadius)
    r.1.toConfig univ
  /-- Every point of `Q` lies about one of the real backgrounds. -/
  exists_mem : ∀ q ∈ Q, ∃ r ∈ ℛ, q ∈ stepNbhd G S c.βd c.cF (k + 1)
    (Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ
  /-- The radii of the earlier steps are positive. -/
  radius_pos : ∀ j ∈ Icc 1 k, 0 < (bs j).stepRadius
  /-- The comparison of the radii in [WL] `sec:carried-complex`(d). -/
  radius_le : ∀ j ∈ Icc 1 k,
    (bs (k + 1)).stepRadius ≤ carriedKappa β₀ (k + 1 - j) * (bs j).stepRadius
  /-- The smallness of [WL] `eq:carried-smallness` at the real backgrounds. -/
  curvature : ∀ r ∈ ℛ, ∀ j ∈ Icc 1 k, ∀ X,
    HasCarriedCurvature S j X r.1.toConfig (bs j).stepRadius c.cF cG

/-- The change of scale for the points of `CarriedPoints` ([WL] `lem:space-inclusion`(iii)): the
bounds at the step `j = k + 1 - m`, on any set of sites. -/
theorem CarriedPoints.carriedStepBounds {S : Scales} {c : DressedLoopConstants Λ}
    {bs : ℕ → DressedLoopBounds}
    {ℛ : Set (GField G S.size × PairOn N (univ : Finset (Site S.size)))}
    {Q : Set (PairOn N (univ : Finset (Site S.size)))} (h : CarriedPoints G S β₀ Kf cG c bs k ℛ Q)
    (hKf : 0 ≤ Kf) {j : ℕ} (hj : j ∈ Icc 1 k)
    (hm : generationThreshold S.L β₀ Kf ≤ k + 1 - j) {V : GField G S.size}
    {q : PairOn N (univ : Finset (Site S.size))}
    (hq : q ∈ stepNbhd G S c.βd c.cF (k + 1) (Kf * (bs (k + 1)).stepRadius) V.toConfig univ)
    (X : Finset (Site S.size)) :
    ∃ A, CarriedStepBounds G S c.βd c.cF j
      (carriedRadiusFactor S.L β₀ Kf (k + 1 - j) 1 * (bs j).stepRadius)
      (carriedRadiusFactor S.L β₀ Kf (k + 1 - j) 2 * (bs j).stepRadius) V.toConfig
      (q.restrict (subset_univ X)) A := by
  obtain ⟨A, hA⟩ := mem_stepNbhd.mp hq
  have hA' := hA.restrict (subset_univ X)
  have hjm : j + (k + 1 - j) = k + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le (mem_Icc.mp hj).2)
  rw [← hjm] at hA'
  refine ⟨A, (hA'.carriedStepBounds hm c.βd_pos.le c.cF_pos.le (h.radius_pos j hj).le ?_).2⟩
  rw [hjm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.radius_le j hj) hKf

section Supremum

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hk : k + 1 ≤ C.k}
  {W : TermGroup C γ hk} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {π : ∀ i, UnitaryRep G (d i)} {P : GenerationParams}
  {ℛ : Set (GField G C.size × PairOn N (univ : Finset (Site C.size)))}
  {Q : Set (PairOn N (univ : Finset (Site C.size)))}
  {D : Set (PairOn N (W.2.dependenceSet (8 * C.M)))}
  {f f' : PairOn N (W.2.dependenceSet (8 * C.M)) →
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}

/-- **The supremum of a carried group on two tori** ([WL] `eq:carried-pointwise` with
`prop:torus-consistency`(iii)), for a group made before the step `k + 1`: the supremum of the norm
`N` of `eq:pair-norm` over the points `Q` of the step `k + 1` is at most twice that over the real
pairs `ℛ`, plus the excess times the norm `𝒩` of the two insertions on the domain `D` of production.
This is the hypothesis `hstep` of `DressedLoopForm.tsum_carried_le_of_sizes`. Assumed here are
* `hD`, that `D` contains the production neighbourhoods about the real backgrounds (expected from
  `sec:carried-complex`(b));
* `hlow`, for the generations `m < m₀`, that `D` contains the points (expected from
  `lem:space-inclusion`(ii));
* `hred`, for `m ≥ m₀` and `δ_W ≤ μ_c`, the reduced pair of `eq:reduced-datum` (along the run from
  `eventually_termGroup_hasReducedPair`). -/
theorem TermGroup.iSup_pairNorm_insertion_le (ρ : ℝ≥0) (hG : G.LieInput)
    (hQ : CarriedPoints G C.toScales P.β₀ P.Kf cG c bs k ℛ Q) (hW : W.1.val + 1 < k + 1)
    (hf : ∀ r ∈ ℛ, W.IsCovariantInsertion π c bs r.1 f)
    (hf' : ∀ r ∈ ℛ, W.IsCovariantInsertion π c bs r.1 f')
    (hΛ : 1 ≤ Λ) (hcG : 0 < cG) (hμ : P.μ = carriedCutoff C.M c.cF cG)
    (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hD : ∀ r ∈ ℛ, W.productionNbhd c bs r.1 ⊆ D)
    (hlow : k - W.1.val < generationThreshold C.L P.β₀ P.Kf →
      ∀ q ∈ Q, q.restrict (subset_univ _) ∈ D)
    (hred : generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val →
      W.carriedDiameter Λ (k - W.1.val) ≤ carriedCutoff C.M c.cF cG →
      ∀ r ∈ ℛ, ∀ q ∈ Q, q ∈ stepNbhd G C.toScales c.βd c.cF (k + 1)
        (P.Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ →
      W.HasReducedPair π c bs r.1 (q.restrict (subset_univ _))
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 2)
        (W.carriedDiameter Λ (k - W.1.val))) :
    ⨆ q ∈ Q, ENNReal.ofReal (pairNorm ℂ ρ
        (f (q.restrict (subset_univ _)), f' (q.restrict (subset_univ _)))) ≤
      2 * (⨆ r ∈ ℛ, ENNReal.ofReal (pairNorm ℂ ρ
        (f (r.2.restrict (subset_univ _)), f' (r.2.restrict (subset_univ _))))) +
      ENNReal.ofReal (P.excessFactor C.L c.ν (k - W.1.val) W.2.size
        (W.carriedDiameter Λ (k - W.1.val))) * pairSup ρ D f f' := by
  refine iSup₂_le fun q hq ↦ ?_
  obtain ⟨r, hr, hqr⟩ := hQ.exists_mem q hq
  have hj : W.1.val + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨Nat.le_add_left _ _, Nat.le_of_lt_succ hW⟩
  have hm : k + 1 - (W.1.val + 1) = k - W.1.val := Nat.add_sub_add_right _ _ _
  have ha := hQ.radius_pos _ hj
  have hδ₀ : 0 ≤ W.carriedDiameter Λ (k - W.1.val) :=
    (by positivity : (0 : ℝ) ≤ ((C.L : ℝ) ^ (k - W.1.val))⁻¹).trans
      (W.inv_pow_le_carriedDiameter hΛ _)
  have bounds {q' : PairOn N (univ : Finset (Site C.size))} (hq' : q' ∈ stepNbhd G C.toScales c.βd
      c.cF (k + 1) (P.Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ)
      (h : generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val) :=
    hm ▸ hQ.carriedStepBounds P.radius_nonneg hj (h.trans_eq hm.symm) hq'
      (W.2.dependenceSet (8 * C.M))
  have hpos : 0 < P.excessFactor C.L c.ν (k - W.1.val) W.2.size
      (W.carriedDiameter Λ (k - W.1.val)) := by
    refine P.excessFactor_pos C.L_pos (fun h ↦ ?_)
      (hcpl ▸ zero_lt_two.trans_le (le_max_left _ _)) hδ₀
    obtain ⟨A, hA⟩ := bounds hqr h
    exact (hA.radiusFactor_bounds ha h).1
  by_cases htop : pairSup ρ D f f' = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne', add_top]
    exact le_top
  obtain ⟨S, δ, hS, hδ, hb, hSδ⟩ := exists_bounds_of_pairSup_ne_top htop
  have key : pairNorm ℂ ρ (f (q.restrict (subset_univ _)), f' (q.restrict (subset_univ _))) ≤
      2 * pairNorm ℂ ρ (f (r.2.restrict (subset_univ _)), f' (r.2.restrict (subset_univ _))) +
        P.excessFactor C.L c.ν (k - W.1.val) W.2.size (W.carriedDiameter Λ (k - W.1.val)) *
          (S + ρ * δ) := by
    -- the forms of the two pairs exist from the generation `m₀` on
    obtain ⟨A, B, hAB⟩ : ∃ A B, generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val →
        CarriedStepBounds G C.toScales c.βd c.cF (W.1 + 1) _ _ r.1.toConfig
          (q.restrict (subset_univ _)) A ∧
        CarriedStepBounds G C.toScales c.βd c.cF (W.1 + 1) _ _ r.1.toConfig
          (r.2.restrict (subset_univ _)) B := by
      by_cases h : generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val
      · obtain ⟨A, hA⟩ := bounds hqr h
        obtain ⟨B, hB⟩ := bounds (hQ.real_mem r hr) h
        exact ⟨A, B, fun _ ↦ ⟨hA, hB⟩⟩
      · exact ⟨0, 0, fun h' ↦ absurd h' h⟩
    exact TermGroup.pairNorm_insertion_le_excessFactor P ρ hG (hf r hr) (hf' r hr)
      (fun y hy ↦ hb y (hD r hr hy)) hΛ ha hcG (hQ.curvature r hr _ hj _) hμ hcpl
      (fun h ↦ hb _ (hlow h q hq)) fun h ↦ ⟨(hAB h).2, fun b ↦ hQ.real_eq r hr _, (hAB h).1,
        fun hδW ↦ hred h hδW r hr q hq hqr⟩
  rw [← hSδ, ← ENNReal.ofReal_mul hpos.le]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  gcongr
  exact le_iSup₂ (f := fun (r : GField G C.size × PairOn N (univ : Finset (Site C.size)))
    (_ : r ∈ ℛ) ↦ ENNReal.ofReal (pairNorm ℂ ρ
      (f (r.2.restrict (subset_univ _)), f' (r.2.restrict (subset_univ _))))) r hr

/-- **The supremum of a carried group** ([WL] `eq:carried-pointwise`) for one covariant insertion:
the case `f = f'`, `ρ = 0` of `TermGroup.iSup_pairNorm_insertion_le`, with the same assumptions. -/
theorem TermGroup.iSup_enorm_insertion_le (hG : G.LieInput)
    (hQ : CarriedPoints G C.toScales P.β₀ P.Kf cG c bs k ℛ Q) (hW : W.1.val + 1 < k + 1)
    (hf : ∀ r ∈ ℛ, W.IsCovariantInsertion π c bs r.1 f)
    (hΛ : 1 ≤ Λ) (hcG : 0 < cG) (hμ : P.μ = carriedCutoff C.M c.cF cG)
    (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hD : ∀ r ∈ ℛ, W.productionNbhd c bs r.1 ⊆ D)
    (hlow : k - W.1.val < generationThreshold C.L P.β₀ P.Kf →
      ∀ q ∈ Q, q.restrict (subset_univ _) ∈ D)
    (hred : generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val →
      W.carriedDiameter Λ (k - W.1.val) ≤ carriedCutoff C.M c.cF cG →
      ∀ r ∈ ℛ, ∀ q ∈ Q, q ∈ stepNbhd G C.toScales c.βd c.cF (k + 1)
        (P.Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ →
      W.HasReducedPair π c bs r.1 (q.restrict (subset_univ _))
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 2)
        (W.carriedDiameter Λ (k - W.1.val))) :
    ⨆ q ∈ Q, ‖f (q.restrict (subset_univ _))‖ₑ ≤
      2 * (⨆ r ∈ ℛ, ‖f (r.2.restrict (subset_univ _))‖ₑ) +
      ENNReal.ofReal (P.excessFactor C.L c.ν (k - W.1.val) W.2.size
        (W.carriedDiameter Λ (k - W.1.val))) * ⨆ y ∈ D, ‖f y‖ₑ := by
  have h := TermGroup.iSup_pairNorm_insertion_le 0 hG hQ hW hf hf hΛ hcG hμ hcpl hD hlow hred
  simpa only [pairNorm_apply, max_self, NNReal.coe_zero, zero_mul, add_zero, ofReal_norm,
    pairSup_zero_self] using h

/-- **The supremum of a carried insertion of a dressed loop** ([WL] `eq:carried-pointwise`), at zero
outer variables, with the excess `FullDressedLoopForm.excess` of the supremum `productionSup` over
the domain `eq:production-space`. The insertion is covariant by `def:dressed-loop`(iii). Assumed
here are `hreal`, that the backgrounds are real configurations of the step of production (expected
from `sec:carried-complex`(b)), `hlow`, that for `m < m₀` the points lie in the domain of production
(expected from `lem:space-inclusion`(ii)), and `hred`, the reduced pair of `eq:reduced-datum`. -/
theorem FullDressedLoopForm.IsFullyDressed.iSup_enorm_insertion_le [Fintype κ]
    {t : CoreTerm C G (k + 1)} {F : FullDressedLoopForm t γ (d := d)}
    {W : TermGroup C γ t.label.ord_le} {u : ℂ} {hG : G.LieInput}
    (h : F.IsFullyDressed π c bs u hG) (hW : W ∈ F.groups) (hWk : W.1.val + 1 < k + 1)
    (hQ : CarriedPoints G C.toScales P.β₀ P.Kf cG c bs k ℛ Q)
    (hΛ : 1 ≤ Λ) (hcG : 0 < cG) (hμ : P.μ = carriedCutoff C.M c.cF cG)
    (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hreal : ∀ r ∈ ℛ, (r.1, 0) ∈ F.realConf (W.1 + 1))
    (hlow : k - W.1.val < generationThreshold C.L P.β₀ P.Kf →
      ∀ q ∈ Q, (q.restrict (subset_univ _), 0) ∈ F.productionSpace c bs W)
    (hred : generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val →
      W.carriedDiameter Λ (k - W.1.val) ≤ carriedCutoff C.M c.cF cG →
      ∀ r ∈ ℛ, ∀ q ∈ Q, q ∈ stepNbhd G C.toScales c.βd c.cF (k + 1)
        (P.Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ →
      W.HasReducedPair π c bs r.1 (q.restrict (subset_univ _))
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 2)
        (W.carriedDiameter Λ (k - W.1.val))) :
    ⨆ q ∈ Q, ‖F.insertion W (q.restrict (subset_univ _)) 0‖ₑ ≤
      2 * (⨆ r ∈ ℛ, ‖F.insertion W (r.2.restrict (subset_univ _)) 0‖ₑ) +
      FullDressedLoopForm.excess P c (fun W ↦ W.carriedDiameter Λ (k - W.1.val))
        (F.productionSup c bs) W := by
  refine (TermGroup.iSup_enorm_insertion_le (D := {y | (y, 0) ∈ F.productionSpace c bs W}) hG hQ hWk
    (fun r hr ↦ h.isCovariantInsertion hW (hreal r hr)) hΛ hcG hμ hcpl
    (fun r hr y hy ↦ mem_productionSpace_of_mem_productionNbhd (hreal r hr) hy) hlow hred).trans ?_
  refine add_le_add le_rfl (mul_le_mul' le_rfl (iSup₂_le fun y hy ↦ ?_))
  exact F.enorm_insertion_le_productionSup c bs hy

/-- **The carried groups in the supremum clause on two tori** ([WL] `eq:carried-sup` with
`prop:torus-consistency`(iii)), for pairs of covariant insertions `(f W, f' W)`, with
`D₀ = C_χ ρ̃_{k+1} δ̄*`. The size at the step `k + 1` is the supremum of the norm `N` of
`eq:pair-norm` over the points `Q`. Besides the assumptions of
`TermGroup.iSup_pairNorm_insertion_le` for each group, assumed here are
* `hprod`, the production clause for sizes `Z`, and `hy`, that `Z` bounds the norm `𝒩` of the pair
  on the domain of production (expected from `cor:production-bound` for the pairs);
* `hdev`, the sum over the real pairs (expected from `eq:tail-clause`);
* `hratio`, the ratio of the `ρ` of two steps (expected from `eq:rho-ratio`). -/
theorem DressedLoopForm.tsum_iSup_pairNorm_insertion_le {t : CoreTerm C G (k + 1)}
    {H : DressedLoopForm t γ (d := d)} {A : Set (TermGroup C γ t.label.ord_le)} {𝔫 : κ × ℕ}
    {D : ∀ W : TermGroup C γ t.label.ord_le, Set (PairOn N (W.2.dependenceSet (8 * C.M)))}
    {f f' : ∀ W : TermGroup C γ t.label.ord_le, PairOn N (W.2.dependenceSet (8 * C.M)) →
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    {Z : TermGroup C γ t.label.ord_le → ℝ≥0∞} {a : ℕ → ℝ} {CS D₀ : ℝ} (ρ : ℝ≥0) (hG : G.LieInput)
    (hQ : CarriedPoints G C.toScales P.β₀ P.Kf cG c bs k ℛ Q)
    (hf : ∀ W ∈ carriedGroups A 𝔫, ∀ r ∈ ℛ, W.IsCovariantInsertion π c bs r.1 (f W))
    (hf' : ∀ W ∈ carriedGroups A 𝔫, ∀ r ∈ ℛ, W.IsCovariantInsertion π c bs r.1 (f' W))
    (hΛ : 1 ≤ Λ) (hcG : 0 < cG) (hμ : P.μ = carriedCutoff C.M c.cF cG)
    (hcpl : P.cpl = carriedPlainFactor C.L c.cF cG)
    (hU : P.U = unitConstant Λ * C.M)
    (hD : ∀ W ∈ carriedGroups A 𝔫, ∀ r ∈ ℛ, W.productionNbhd c bs r.1 ⊆ D W)
    (hlow : ∀ W ∈ carriedGroups A 𝔫, k - W.1.val < generationThreshold C.L P.β₀ P.Kf →
      ∀ q ∈ Q, q.restrict (subset_univ _) ∈ D W)
    (hred : ∀ W ∈ carriedGroups A 𝔫, generationThreshold C.L P.β₀ P.Kf ≤ k - W.1.val →
      W.carriedDiameter Λ (k - W.1.val) ≤ carriedCutoff C.M c.cF cG →
      ∀ r ∈ ℛ, ∀ q ∈ Q, q ∈ stepNbhd G C.toScales c.βd c.cF (k + 1)
        (P.Kf * (bs (k + 1)).stepRadius) r.1.toConfig univ →
      W.HasReducedPair π c bs r.1 (q.restrict (subset_univ _))
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 1)
        (carriedRadiusFactor C.L P.β₀ P.Kf (k - W.1.val) 2)
        (W.carriedDiameter Λ (k - W.1.val)))
    (hy : ∀ W ∈ carriedGroups A 𝔫, pairSup ρ (D W) (f W) (f' W) ≤ Z W)
    (hL : (1 + P.β₀) ^ 6 < C.L) (hCS : 0 ≤ CS) (ha : 0 ≤ a (k + 1))
    (hratio : ∀ j ∈ Icc 1 k, a j ≤ (1 + P.β₀) ^ (6 * (k + 1 - j)) * a (k + 1))
    (hprod : ∀ j (hj : j ∈ Icc 1 k) (𝔪 : κ × ℕ), ∑' W,
      {W | W ∈ A ∧ W.IsMadeAtStep j
        ((Nat.le_succ_of_le (mem_Icc.mp hj).2).trans t.label.ord_le) (.inl 𝔪)}.indicator
        (H.sizedProductionWeight c Z) W ≤ ENNReal.ofReal (2 * CS * a j))
    (hD₀ : 0 ≤ D₀)
    (hdev : ∑' W, (carriedGroups A 𝔫).indicator (fun W ↦ H.supMultiplier c W *
        ⨆ r ∈ ℛ, ENNReal.ofReal (pairNorm ℂ ρ (f W (r.2.restrict (subset_univ _)),
          f' W (r.2.restrict (subset_univ _))))) W ≤ ENNReal.ofReal D₀) :
    ∑' W, (carriedGroups A 𝔫).indicator (fun W ↦ H.supMultiplier c W *
        ⨆ q ∈ Q, ENNReal.ofReal (pairNorm ℂ ρ (f W (q.restrict (subset_univ _)),
          f' W (q.restrict (subset_univ _))))) W ≤
      ENNReal.ofReal (2 * D₀ + 2 * P.generationConstant C.L c.ν * CS * a (k + 1)) := by
  refine DressedLoopForm.tsum_carried_le_of_sizes (ρ := a)
    (δ := fun W ↦ W.carriedDiameter Λ (k - W.1.val)) hy (fun W _ ↦ le_of_eq ?_) hL hCS ha hratio
    hprod hD₀ (fun W hW ↦ TermGroup.iSup_pairNorm_insertion_le ρ hG hQ hW.2.1 (hf W hW) (hf' W hW)
      hΛ hcG hμ hcpl (hD W hW) (hlow W hW) (hred W hW)) hdev
  rw [hU, TermGroup.carriedDiameter, mul_assoc 2]

end Supremum

/-- **The points of a step along the run** ([WL] `lem:space-inclusion`(iii),
`sec:carried-complex`(d)): for the radii `eq:step-radius` of the run the comparison of the radii in
`CarriedPoints` holds. Assumed here are the position of the real pairs and of the points at the step
`k + 1` (expected from the proof of `lem:space-inclusion`(iii)) and the smallness of the curvature
at the real backgrounds (expected from `eq:carried-smallness`). -/
theorem ParameterConstants.TubeSetting.carriedPoints_runBounds {L : ℕ}
    {PC : ParameterConstants L} (T : PC.TubeSetting) (x : ℕ → ℝ)
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ}
    (E : Ensemble (T.cubeSystem.cellNum j₀) G) (hq₀ : 0 ≤ PC.q₀) (hk : k + 1 ≤ T.k)
    {ℛ : Set (GField G T.cubeSystem.size × PairOn N (univ : Finset (Site T.cubeSystem.size)))}
    {Q : Set (PairOn N (univ : Finset (Site T.cubeSystem.size)))}
    (hreal : ∀ r ∈ ℛ, (∀ b, r.2.U b = r.1.toConfig b.1.1 b.1.2) ∧
      r.2 ∈ stepNbhd G T.cubeSystem.toScales c.βd c.cF (k + 1)
        (Kf * (T.runBounds c x E (k + 1)).stepRadius) r.1.toConfig univ)
    (hpt : ∀ q ∈ Q, ∃ r ∈ ℛ, q ∈ stepNbhd G T.cubeSystem.toScales c.βd c.cF (k + 1)
      (Kf * (T.runBounds c x E (k + 1)).stepRadius) r.1.toConfig univ)
    (hcurv : ∀ r ∈ ℛ, ∀ j ∈ Icc 1 k, ∀ X, HasCarriedCurvature T.cubeSystem.toScales j X
      r.1.toConfig (T.runBounds c x E j).stepRadius c.cF cG) :
    CarriedPoints G T.cubeSystem.toScales PC.β₀ Kf cG c.toDressedLoopConstants (T.runBounds c x E)
      k ℛ Q where
  real_eq r hr := (hreal r hr).1
  real_mem r hr := (hreal r hr).2
  exists_mem := hpt
  radius_pos j hj := T.runBounds_stepRadius_pos x c E
    (((mem_Icc.mp hj).2.trans (Nat.le_succ k)).trans hk)
  radius_le j hj := by
    have hjk := (mem_Icc.mp hj).2
    have hjm : j + (k + 1 - j) = k + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le hjk)
    have h := T.runBounds_stepRadius_le_mul (m := k + 1 - j) (Kf := 1) x c E hq₀ (by omega)
      (hjm.trans_le hk) le_rfl
    rwa [hjm, one_mul] at h
  curvature := hcurv

end CoreLean.WilsonLoop
