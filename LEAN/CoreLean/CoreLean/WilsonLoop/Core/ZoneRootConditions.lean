import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
import CoreLean.WilsonLoop.Core.CellCentreDistance
import CoreLean.WilsonLoop.Core.EvaluationRoots
import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
import CoreLean.WilsonLoop.Core.TrivialMoveConditions

/-!
# The roots of the first form satisfy the explicit conditions

The roots of the first form of the sets `𝔈°_m(X̂; ρ̄)` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, the sets before `prop:deep-membership`; `zoneRoots`,
`Core/EvaluationRoots.lean`) are the pairs `(e^{ia₀ℋ(B)}, J(e^{ia₀ℋ(B)}))` of upstream's charts at
the trivial pair (`ZoneChart`), whose field `ℋ(B) = zoneH c B` is bounded as in
`eq:background-bounds`: `‖ℋ‖_{∞,*} + ‖D^*Dℋ‖_{∞,(-3)} + ‖Δℋ‖_{∞,(-3)} ≤ C_mm‖B‖_∞` (the chart's
`move`).  These norms weigh a site with the spacing of its block, and for a root at the scale `m`
on `X̂` the layer of the sequence has an index of at least `m` at the points whose blocks contain a
site of `X̂`: the blocks of the sites of `X̂` have the spacing at least `a_m`.  So `ℋ` has the size
`ρ = C_mm‖B‖_∞` at the scale `m` on `X̂` (`IsFieldOfSize`), and `a_m³|D^*Dℋ| ≤ ρ` there.  By
`Core/TrivialMoveConditions.lean` the root then satisfies the explicit conditions (E1)–(E4) of
`def:evaluation-pairs` with the radii `ρ̄⁺` and the gauge field `1`, when `ρ` is small against the
radii, and it is a pair of the sets `𝔈°` built on the roots of the first form.

## Main statements

* `CoreLean.Lattices.SeqDom.sc_bc_mem_detSet`, `CoreLean.Lattices.SeqDom.ef_mem_Δy_sc_bc`: a fine
  site lies in the block `Δ(y)` of the point `y` of the determining set at its own scale.
* `CoreLean.WilsonLoop.spacing_le_vectorBlockSpacing_zoneT`: at the sites of `X̂` the blocks of the
  sequence of a root of the first form have the spacing at least `a_m`.
* `CoreLean.WilsonLoop.isFieldOfSize_zoneH`,
  `CoreLean.WilsonLoop.spacing_pow_mul_norm_Ds2_D1_zoneH_le`: the field of a chart has the size
  `C_mm‖B‖_∞` at the scale `m` on `X̂`, with its second differences.
* `CoreLean.WilsonLoop.hasExplicitConditions_plusBounds_trivial_move`: a moved trivial pair whose
  field is small against the radii satisfies the explicit conditions with the radii `ρ⁺`.
* `CoreLean.WilsonLoop.hasExplicitConditions_zoneE`: so does a root of the first form whose data
  are small against the radii.
* `CoreLean.WilsonLoop.isEvaluationPair_ofZone_zoneE`: such a root is a pair of `𝔈°_m(X̂; ρ̄)`
  formed with the roots `EvaluationRoots.ofZone`.

## Implementation notes

* **The smallness of the data is a hypothesis.**  The Core's roots of the first form ask of `B`
  only `‖B(c)‖ ≤ C_d ε_B` with `C'_d ε_B ≤ a^v_1` and the bound `Σ_B ≤ ϱ⋆` of its weighted
  supremum at the points whose blocks meet `X̂` (`eq:weighted-data`), and the radii and the bounds
  of the layers (`lem:layer-gauge-condition`, `cor:through-layers`) carry the conditions.  Here
  the global bound `C_mm‖B‖_∞` of upstream's chart takes the place of these local bounds, and the
  lemmas assume that it is small against the radii (`20 C_J C_mm‖B‖_∞ ≤ (1 - β)ρ_{0,i}`,
  `2 C_mm‖B‖_∞ ≤ (1 - β)ρ_{1,i}` and `1536 N C_mm‖B‖_∞ ≤ 1`).  The version local in `Σ_B`, from
  the decay of the derivatives in `B` (`eq:background-derivative`, the chart's `inner`), is a
  debt.
* **The second entry** is `p = J(e^{ia₀ℋ})` with `K = 0`, `ψ = 0`
  (`isLayerPairRep_trivial_move`).

## References

* Core `def:evaluation-pairs`, the sets `𝔈°` before `prop:deep-membership`, `eq:weighted-data`,
  `thm:background-field`(ii), `eq:background-bounds`, `def:norms`, `eq:layer-factor-plus`,
  `lem:layer-gauge-condition`, `cor:through-layers`.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The block of a fine site -/

namespace Lattices.SeqDom

variable (S : SeqDom) (x : Site (SequenceAverages.N0 S))

/-- **The block of a fine site is a block of the determining set**: the centre `y` of the block of
the scale `j(x)` of a fine site `x` lies in the layer `Γ_{j(x)}`, so that `(j(x), y)` is a point of
the determining set `𝐁` (`eq:layers`). -/
theorem sc_bc_mem_detSet :
    (S.toDomSeq.sc x, S.ef (SmallFieldBlocks.bc S.toDomSeq x)) ∈ S.detSet := by
  have hk : S.toDomSeq.sc x ≤ S.k := S.toDomSeq.sc_le x
  refine ⟨hk, ⟨(S.mem_iff_cen hk x).1 (S.toDomSeq.mem_sc x), S.ef_cen_mem_TL _ x⟩, ?_⟩
  have h := S.toDomSeq.not_mem_sc_succ (SmallFieldBlocks.bc S.toDomSeq x)
  rwa [SmallFieldBlocks.bc, S.toDomSeq.sc_cen] at h

/-- **A fine site lies in the block of its own scale** `Δ(y)`, `y` the centre of the block of the
scale `j(x)` of `x`. -/
theorem ef_mem_Δy_sc_bc :
    S.ef x ∈ S.Δy (S.toDomSeq.sc x, S.ef (SmallFieldBlocks.bc S.toDomSeq x)) :=
  S.mem_Δy.2 ⟨S.ef_mem_Δ_cen _ x, S.ef_mem_TL0 x⟩

/-- **The scale of a fine site is at least `m`** if the layers of the points of the determining set
whose blocks contain it have an index of at least `m`. -/
theorem le_sc_of_forall_detSet {m : ℕ} (h : ∀ q ∈ S.detSet, S.ef x ∈ S.Δy q → m ≤ q.1) :
    m ≤ S.toDomSeq.sc x :=
  h _ (S.sc_bc_mem_detSet x) (S.ef_mem_Δy_sc_bc x)

end Lattices.SeqDom

namespace WilsonLoop

open Lattices RetainedSmallField RetainedVariational SequenceIndex

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G}
  {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {l : ℕ} {hl : l ≤ C.seqDom.k} {m : ℕ}
  {X : Finset (Site C.size)}

/-! ### The units of the sites of a root -/


/-- **The blocks of the sites of a root of the first form have the spacing at least `a_m`**: if
the layer of the minimal sequence of a chart has an index of at least `m` at the points of the
determining set whose blocks contain a site of `X`, then at a site of `X` the spacing of its block
is at least `a_m`. -/
theorem spacing_le_vectorBlockSpacing_zoneT
    (hlay : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) → m ≤ q.1)
    {x : Site C.size} (hx : x ∈ X) :
    C.spacing m ≤
      WalkLocal.vectorBlockSpacing (zoneT C.seqDom P.setting.pair Z l hl)
        (x.cast (size_eq_N0_zoneT P hl)) := by
  set T := zoneT C.seqDom P.setting.pair Z l hl
  have hef : T.ef (x.cast (size_eq_N0_zoneT P hl)) = C.emb x := by
    exact (C.ef_seqDomOf C.eM C.eM_le_mT (x.cast C.size_eq_N0)).trans
      (congrArg C.emb (Site.cast_symm_cast C.size_eq_N0 x))
  have hm : m ≤ T.toDomSeq.sc (x.cast (size_eq_N0_zoneT P hl)) :=
    T.le_sc_of_forall_detSet _ fun q hq hxq ↦ hlay q hq ⟨x, hx, hef ▸ hxq⟩
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have ha₀ : SequenceAverages.a0 T = C.spacing 0 := by
    change SequenceAverages.a0 C.seqDom = _
    exact DomainSeq.a0_toSeqDom _
  rw [C.toScales.spacing_eq_pow_mul, WalkLocal.vectorBlockSpacing, ha₀, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hm) (C.spacing_pos 0).le

/-! ### The size of the field of a chart -/

/-- **The bound `eq:background-bounds` of the field of a chart** (upstream's `ZoneChart.move`):
`‖ℋ(B)‖_{∞,*} + ‖D^*Dℋ(B)‖_{∞,(-3)} + ‖Δℋ(B)‖_{∞,(-3)} ≤ C_mm‖B‖_∞` in the polydisc of the
chart, for `B` with values in `𝔤^c`. -/
theorem backgroundFieldNorm_zoneH_le (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hB : ∀ b, B b ∈ G.lieC)
    (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair) :
    backgroundFieldNorm (S := zoneT C.seqDom P.setting.pair Z l hl) 1 (zoneH c B) ≤
      P.setting.consts.Cmm * ‖B‖ := by
  have h : backgroundFieldNorm (S := zoneT C.seqDom P.setting.pair Z l hl)
      (supportedConfigValue (zoneT C.seqDom P.setting.pair Z l hl)
        ((zoneT C.seqDom P.setting.pair Z l hl).ef ⁻¹' Z) (zoneOne C.seqDom P.setting.pair Z l hl))
      (zoneH c B) ≤ P.setting.consts.Cmm * ‖B‖ :=
    (c.move.2.2 B hBn hB).2.2.2.2.2.1
  rwa [supportedConfigValue_zoneOne] at h

/-- The field of a chart is the transported field on the lattice of the cube system. -/
theorem cast_zoneForm (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    (B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat) :
    Form1.cast (size_eq_N0_zoneT P hl) (zoneForm c B) = zoneH c B := by
  rw [zoneForm, Form1.cast_cast]
  exact Form1.cast_rfl _

/-- **The field of a chart has the size `C_mm‖B‖_∞` at the scale `m` on `X`** (Core
`eq:background-bounds` in the units of `a_m`): `a_m|ℋ| ≤ C_mm‖B‖_∞` and `a_m²|∇ℋ| ≤ C_mm‖B‖_∞`
on the bonds and the plaquettes of `X`, when the layer of the sequence has an index of at least
`m` at the points whose blocks contain a site of `X`. -/
theorem isFieldOfSize_zoneH (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hB : ∀ b, B b ∈ G.lieC)
    (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hlay : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) → m ≤ q.1) :
    IsFieldOfSize C.toScales 1 X m (P.setting.consts.Cmm * ‖B‖) (zoneForm c B) := by
  have h := backgroundFieldNorm_zoneH_le c hB hBn
  rw [← cast_zoneForm, ← Config.cast_one (size_eq_N0_zoneT P hl)] at h
  refine ⟨fun b hb ↦ ?_, fun x μ ν hp ↦ ?_⟩
  · have hx := spacing_le_vectorBlockSpacing_zoneT hlay (mem_bondsIn.1 hb).1
    have h1 := mul_norm_le_backgroundFieldNorm
      (V := (1 : Config N C.size).cast (size_eq_N0_zoneT P hl))
      (A := Form1.cast (size_eq_N0_zoneT P hl) (zoneForm c B)) hx b.1
    rw [Form1.cast_apply_cast] at h1
    exact h1.trans h
  · have hx := spacing_le_vectorBlockSpacing_zoneT hlay (hp (mem_plaqCorners_self x μ ν))
    have h1 := sq_mul_norm_Dfw_le_backgroundFieldNorm
      (V := (1 : Config N C.size).cast (size_eq_N0_zoneT P hl))
      (A := Form1.cast (size_eq_N0_zoneT P hl) (zoneForm c B)) (C.spacing_pos m).le hx μ ν
    rw [aC_zoneT, Dfw_cast] at h1
    exact h1.trans h

/-- **The second differences of the field of a chart** (Core `eq:background-bounds` in the units
of `a_m`): `a_m³|D^*Dℋ| ≤ C_mm‖B‖_∞` at the sites of `X`, when the layer of the sequence has an
index of at least `m` at the points whose blocks contain a site of `X`. -/
theorem spacing_pow_mul_norm_Ds2_D1_zoneH_le (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hB : ∀ b, B b ∈ G.lieC)
    (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hlay : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) → m ≤ q.1)
    {x : Site C.size} (hx : x ∈ X) (μ : Fin 4) :
    C.spacing m ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 (zoneForm c B)) μ x‖ ≤
      P.setting.consts.Cmm * ‖B‖ := by
  have h := backgroundFieldNorm_zoneH_le c hB hBn
  rw [← cast_zoneForm, ← Config.cast_one (size_eq_N0_zoneT P hl)] at h
  have h1 := pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm
    (V := (1 : Config N C.size).cast (size_eq_N0_zoneT P hl))
    (A := Form1.cast (size_eq_N0_zoneT P hl) (zoneForm c B))
    (C.spacing_pos m).le (spacing_le_vectorBlockSpacing_zoneT hlay hx) μ
  rw [aC_zoneT, Ds2_D1_cast] at h1
  exact h1.trans h

/-! ### The explicit conditions -/

/-- **A moved trivial pair whose field is small against the radii satisfies the explicit
conditions with the radii `ρ⁺`** (Core `def:evaluation-pairs`, `eq:layer-factor-plus`): if the
field `ℋ` with values in `𝔤^c` has the size `0 ≤ ρ` at the scale `m` on `X`, with
`a_m³|D^*Dℋ| ≤ ρ` at the interior bonds and `1536 N ρ ≤ 1`, and `20 C_J ρ ≤ (1 - β)ρ_{0,i}`,
`2ρ ≤ (1 - β)ρ_{1,i}` for `i ≤ m`, then `(e^{ia₀ℋ}, J(e^{ia₀ℋ}))` satisfies (E1)–(E4) with the
radii `ρ⁺` and the gauge field `1`; the factors `c⁺_{m,i} ≥ (1 - β)/2` absorb the constants of
`isLayerPairRep_trivial_move`. -/
theorem hasExplicitConditions_plusBounds_trivial_move (Ω : ℕ → Finset (Site C.size))
    (R : EvaluationRadii) {ρ : ℝ} {H : Form1 N C.size} (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hρ₀ : 0 ≤ ρ) (hρ : 1536 * N * ρ ≤ 1) (hHX : IsFieldOfSize C.toScales 1 X m ρ H)
    (hDD : ∀ b ∈ innerBondsIn X,
      C.spacing m ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1 H) b.1 b.2‖ ≤ ρ)
    (hR : ∀ i ≤ m, 20 * R.CJ * ρ ≤ (1 - P.β) * R.ρ₀ i ∧ 2 * ρ ≤ (1 - P.β) * R.ρ₁ i) :
    HasExplicitConditions P Ω (R.plusBounds P.β m) m
      ((PairOn.trivial : PairOn N X).move (C.spacing 0) P.setting.hG H 0) 1 := by
  refine ⟨H, _, isLayerPairRep_trivial_move P.setting.hG P.Br_nonneg hH hρ₀ hρ hHX hDD
    fun i hi ↦ ?_⟩
  have hc := half_mul_one_sub_le_layerFactorPlus P.β_pos.le P.β_lt_one.le R.half_le_θ
    R.θ_lt_one.le m i
  have h₀ := R.ρ₀_pos i
  have h₁ := R.ρ₁_pos i
  have hCJ := R.one_le_CJ
  obtain ⟨hR₀, hR₁⟩ := hR i hi
  have hβ := P.β_lt_one
  have hc₀ : (1 - P.β) / 2 * R.ρ₀ i ≤ layerFactorPlus P.β R.θ m i * R.ρ₀ i :=
    mul_le_mul_of_nonneg_right hc h₀.le
  have hc₁ : (1 - P.β) / 2 * R.ρ₁ i ≤ layerFactorPlus P.β R.θ m i * R.ρ₁ i :=
    mul_le_mul_of_nonneg_right hc h₁.le
  have hCJρ : ρ ≤ R.CJ * ρ := le_mul_of_one_le_left hρ₀ hCJ
  refine ⟨by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; linarith,
    ?_, by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; positivity,
    by simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]; linarith⟩
  simp only [EvaluationRadii.plusBounds, LayerBounds.explicit]
  rw [le_div_iff₀ (zero_lt_one.trans_le hCJ)]
  nlinarith

/-- **The roots of the first form whose data are small against the radii satisfy the explicit
conditions** (E1)–(E4) of Core `def:evaluation-pairs` with the radii `ρ⁺` and the gauge field `1`
(the sets `𝔈°` before `prop:deep-membership`): for a chart of a minimal sequence whose layer has
an index of at least `m` at the points whose blocks contain a site of `X`, and data `B` with values
in `𝔤^c` in the polydisc of the chart with `ρ = C_mm‖B‖_∞` small (`1536 N ρ ≤ 1`,
`20 C_J ρ ≤ (1 - β)ρ_{0,i}`, `2ρ ≤ (1 - β)ρ_{1,i}` for `i ≤ m`).  The Core asks only
`Σ_B ≤ ϱ⋆` of the weighted supremum of the data (see the module docstring); the smallness of
`‖B‖_∞` is a hypothesis here. -/
theorem hasExplicitConditions_zoneE (Ω : ℕ → Finset (Site C.size)) (R : EvaluationRadii)
    (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hB : ∀ b, B b ∈ G.lieC)
    (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hlay : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) → m ≤ q.1)
    (hρ : 1536 * N * (P.setting.consts.Cmm * ‖B‖) ≤ 1)
    (hR : ∀ i ≤ m, 20 * R.CJ * (P.setting.consts.Cmm * ‖B‖) ≤ (1 - P.β) * R.ρ₀ i ∧
      2 * (P.setting.consts.Cmm * ‖B‖) ≤ (1 - P.β) * R.ρ₁ i) :
    HasExplicitConditions P Ω (R.plusBounds P.β m) m
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm)) 1 := by
  have hHX := isFieldOfSize_zoneH c hB hBn hlay
  have hH := zoneForm_mem_lieC c hB hBn
  have hρ₀ : 0 ≤ P.setting.consts.Cmm * ‖B‖ :=
    mul_nonneg (P.setting.consts.B₆_nonneg.trans P.setting.consts.B₆_le) (norm_nonneg _)
  rw [ofCurrent_zoneE_eq_trivial_move]
  exact hasExplicitConditions_plusBounds_trivial_move Ω R hH hρ₀ hρ hHX
    (fun b hb ↦ spacing_pow_mul_norm_Ds2_D1_zoneH_le c hB hBn hlay
      (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1 b.1) hR

/-! ### The roots of the first form in the sets `𝔈°` -/

/-- **A root of the first form whose data are small against the radii is a pair of
`𝔈°_m(X; ρ̄)`** (Core, the sets `𝔈°` before `prop:deep-membership`, `def:evaluation-pairs`(i)),
for the roots `EvaluationRoots.ofZone` of the first form: on an admissible domain `X` which is
interior at its scale `m ≤ k`, the pair `(e^{ia₀ℋ(B)}, J(e^{ia₀ℋ(B)}))` of a chart of a minimal
sequence of a set `Z ⊇ X`, with data `B` in the polydisc of the chart with values in `𝔤^c`, with
layers of an index of at least `m` and the weighted supremum `Σ_B ≤ ϱ⋆` at the points whose
blocks contain a site of `X`, and with `ρ = C_mm‖B‖_∞` small against the radii as in
`hasExplicitConditions_zoneE`, is a pair of the set with the gauge field `1` (the formation
`IsEvaluationPair.minimiser`). -/
theorem isEvaluationPair_ofZone_zoneE {D : ℕ → Set (Finset (Site C.size))}
    (Ω : ℕ → Finset (Site C.size)) (R : EvaluationRadii) {Klr : ℝ} {hKlr : 0 < Klr} {ρ₁ : ℝ}
    {base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)}
    {base_restrict : IsRestrictClosed base}
    {chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)}
    (hXD : X ∈ D m) (hX : IsInteriorDomain C Ω m X) (hm : m ≤ C.k)
    (c : ZoneChart C.seqDom P.setting.pair Z l hl)
    {B : LBond (zoneT C.seqDom P.setting.pair Z l hl) → Mat} (hZ : C.toTorus X ⊆ Z)
    (hB : ∀ b, B b ∈ G.lieC) (hBn : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hdet : ∀ q ∈ (zoneT C.seqDom P.setting.pair Z l hl).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z l hl).Δy q) →
        m ≤ q.1 ∧ weightedSup _ P.setting.consts.δ B q.2 ≤ starRadius Klr ρ₁)
    (hρ : 1536 * N * (P.setting.consts.Cmm * ‖B‖) ≤ 1)
    (hR : ∀ i ≤ m, 20 * R.CJ * (P.setting.consts.Cmm * ‖B‖) ≤ (1 - P.β) * R.ρ₀ i ∧
      2 * (P.setting.consts.Cmm * ‖B‖) ≤ (1 - P.β) * R.ρ₁ i) :
    IsEvaluationPair P Ω D R (EvaluationRoots.ofZone P Klr hKlr ρ₁ base base_restrict chain) m X
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm)) 1 :=
  .minimiser hXD hX hm (zoneRoots_subset_ofZone m X ⟨Z, l, hl, c, B, hZ, hB, hBn, hdet, rfl⟩)
    (hasExplicitConditions_zoneE Ω R c hB hBn (fun q hq hqX ↦ (hdet q hq hqX).1) hρ hR)

end WilsonLoop

end CoreLean
