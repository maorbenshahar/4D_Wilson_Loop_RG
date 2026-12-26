module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.FieldBoundsCongr

/-!
# The conditions of the evaluation pairs read the pair on its domain

Upstream's data of the evaluation pairs (`PairData`, Core `def:evaluation-pairs`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) carry their configurations and second entry on the whole
fine lattice, but the explicit conditions (E1)–(E4) on a set `X` read them on `X` only: the pair
and the gauge field on the bonds of `X`, the second entry on the interior bonds of `X`, and the
transports of the gauge field along the shortest paths of the pairs of sites whose box lies in `X`,
which run in that box.  Only the memberships `U ∈ G`, `𝐔 ∈ G^c` are asked on the whole lattice.
The same holds for the moved pair (`eq:moved-pair`) over a pair, on the set of the move.

This is what is needed to compare upstream's moves, which move the whole datum, with ours, which
move the restriction of a pair to `X` continued by `1` off `X`.

## Main definitions

* `CoreLean.WilsonLoop.PairData.Agree`: two data with the same scale, label and set `X`, whose
  configurations and gauge fields agree on the bonds of `X` and whose second entries agree on the
  interior bonds of `X`.

## Main statements

* `CoreLean.Transports.IsShortest.ef_mem_pairBox`: a shortest path between two sites runs in the
  box of the pair.
* `CoreLean.WilsonLoop.hol_congr_of_pairBox_subset`: the transport along a shortest path of a
  pair whose box lies in `X` reads the configuration on the bonds of `X`.
* `CoreLean.WilsonLoop.ExplicitConditions.congr`, `CoreLean.WilsonLoop.LayerGauges.congr`: the
  explicit conditions and (E2) read the data on `X`.
* `CoreLean.WilsonLoop.PairData.IsExplicit.congr`: upstream's explicit conditions pass to an
  agreeing datum with the memberships on the whole lattice.
* `CoreLean.WilsonLoop.PairData.Agree.move`: the moves of two agreeing data agree.

## References

* Core `def:evaluation-pairs`, `eq:moved-pair`, `eq:holder`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField PairConcrete LatticePaths
  Transports Blocks WilsonLoop

/-! ### The shortest paths in the box of a pair -/

/-- **A shortest path runs in the box of its ends** (Core `eq:holder`): if `4|x - x'|₁ < N₀`, the
ends of every bond of a shortest path from `x` to `x'` lie in upstream's box `pairBox S O` of the
pair, for cells `O ∋ 0`. -/
theorem Transports.IsShortest.ef_mem_pairBox {S : SeqDom} {x x' : Site (SequenceAverages.N0 S)}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hn : 4 * d1 x x' < SequenceAverages.N0 S) {O : Finset (Fin 4 → ℤ)} (hO : (0 : Fin 4 → ℤ) ∈ O) :
    ∀ b ∈ γ, S.ef b.site ∈ pairBox S O ⟨0, hO⟩ x x' ∧ S.ef b.plus ∈ pairBox S O ⟨0, hO⟩ x x' := by
  have key : ∀ p, d1 x p + d1 p x' = d1 x x' → S.ef p ∈ pairBox S O ⟨0, hO⟩ x x' := fun p hp ↦ by
    have hd := displacement_mem_uIcc hp hn
    refine mem_pairBox_of' S ⟨0, hO⟩ fun ν ↦ ?_
    have hinf : O.inf' ⟨0, hO⟩ (fun o ↦ o ν) ≤ 0 := Finset.inf'_le (fun o : Fin 4 → ℤ ↦ o ν) hO
    have hsup : 0 ≤ O.sup' ⟨0, hO⟩ (fun o ↦ o ν) := Finset.le_sup' (fun o : Fin 4 → ℤ ↦ o ν) hO
    have h1 := hd.1 ν
    have h2 := hd.2 ν
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, displacement] at h1 h2
    constructor <;> omega
  exact fun b hb ↦ ⟨key _ (between_of_shortest hγ b hb).1, key _ (between_of_shortest hγ b hb).2⟩

namespace WilsonLoop

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The transport along a shortest path of a pair whose box lies in `X` reads the configuration
on the bonds of `X`** (Core `eq:holder`), for `4|x - x'|₁ < N₀` and cells `O ∋ 0`. -/
theorem hol_congr_of_pairBox_subset {X : Set Torus} {U U' : Cfg}
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y) {O : Finset (Fin 4 → ℤ)}
    (hO : (0 : Fin 4 → ℤ) ∈ O) {x x' : Fine} (hB : pairBox S O ⟨0, hO⟩ x x' ⊆ X)
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hn : 4 * d1 x x' < SequenceAverages.N0 S) : U.hol γ = U'.hol γ :=
  StraightExtension.hol_congr_of γ fun b hb ↦
    Config.val_eq_of_forall_pos (P := fun y ↦ y ∈ fineSet S X)
      (hB (hγ.ef_mem_pairBox hn hO b hb).1) (hB (hγ.ef_mem_pairBox hn hO b hb).2)
      fun ν y hy hy' ↦ hU ν y ⟨hy, hy'⟩

/-- The plaquette `p_{μν}(x)` of a configuration, for a plaquette of `W`, reads it on the bonds of
`W`. -/
theorem plaq_congr_of_plaqIn {W : Set Fine} {U U' : Cfg}
    (hU : ∀ ν, ∀ y ∈ bondsOf W ν, U ν y = U' ν y) {μ ν : Fin 4} {x : Fine} (hx : PlaqIn W μ ν x) :
    plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨h0, hμ, hν, hμν⟩ := hx
  have e : x + unit _ ν + unit _ μ = x + unit _ μ + unit _ ν := by abel
  rw [plaq_eq, plaq_eq, hU μ x ⟨h0, hμ⟩, hU ν _ ⟨hμ, hμν⟩, hU μ _ ⟨hν, by rw [e]; exact hμν⟩,
    hU ν x ⟨h0, hν⟩]

/-- `D^*_U K` at an interior bond of `W` reads `U` on the bonds of `W`. -/
theorem Ds2_congr_of_isInteriorBond {W : Set Fine} {a : ℂ} {U U' : Cfg}
    (hU : ∀ ν, ∀ y ∈ bondsOf W ν, U ν y = U' ν y) (K : Form2 N (SequenceAverages.N0 S))
    {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S W μ x) : Ds2 a U K μ x = Ds2 a U' K μ x :=
  Ds2_congr_stencil (fun ν hν ↦ by
    obtain ⟨h0, -, h1, -⟩ := (hx.2 ν hν).2
    exact hU ν _ ⟨h0, h1⟩) fun _ _ ↦ ⟨rfl, rfl⟩

/-- **The explicit conditions read the data on `X`** (Core `def:evaluation-pairs`): the
conditions (E1), (E3), (E4) of a pair pass to a pair whose configuration and gauge field agree with
it on the bonds of `X` and whose second entry agrees with it on the interior bonds of `X`, if the
new gauge field has its values in `G` and the new configuration in `G^c` on the whole lattice, for
`4 L^j < N₀`. -/
theorem ExplicitConditions.congr {G : GaugeGroup N} {βd : ℝ} {Ω : ℕ → Set Torus} {j : ℕ}
    {X : Set Torus} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub Ub' : Cfg} {J J' : Forms} {U U' : Cfg}
    {A' : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hN : 4 * S.L ^ j < SequenceAverages.N0 S)
    (hUb : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, Ub ν y = Ub' ν y)
    (hJ : ∀ ν y, IsInteriorBond S (fineSet S X) ν y → J ν y = J' ν y)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y)
    (hreal : ∀ μ x, U' μ x ∈ G.carrier) (hpair : ∀ μ x, Ub' μ x ∈ G.complexified) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub' J' U' A' K ψ p := by
  have hn {i : ℕ} (hi : i ≤ j) {x x' : Fine} (hd : d1 x x' ≤ S.L ^ i) :
      4 * d1 x x' < SequenceAverages.N0 S :=
    (Nat.mul_le_mul_left 4 (hd.trans (Nat.pow_le_pow_right S.Lpos hi))).trans_lt hN
  have hb {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S (fineSet S X) μ x) :
      x ∈ bondsOf (fineSet S X) μ := hx.1
  exact
    { rep := fun μ x hx ↦ by rw [← hUb μ x hx, ← hU μ x hx]; exact h.rep μ x hx
      real_mem := hreal
      pair_mem := hpair
      form_mem := h.form_mem
      plaq_real := fun i x hi μ ν hμν hp ↦ by
        rw [← plaq_congr_of_plaqIn hU hp]; exact h.plaq_real i x hi μ ν hμν hp
      plaq_pair := fun i x hi μ ν hμν hp ↦ by
        rw [← plaq_congr_of_plaqIn hUb hp]; exact h.plaq_pair i x hi μ ν hμν hp
      form_sup := h.form_sup
      form_grad := fun i x hi μ ν hp ↦ by
        have e : gradU (aC S) U A' (μ, ν) x = gradU (aC S) U' A' (μ, ν) x := by
          simp only [gradU, Dfw, hU μ x ⟨hp.1, hp.2.1⟩]
        rw [← e]; exact h.form_grad i x hi μ ν hp
      K_mem := h.K_mem
      ψ_mem := h.ψ_mem
      p_mem := h.p_mem
      K_skew := h.K_skew
      second := fun μ x hx ↦ by
        rw [← hJ μ x hx, ← Ds2_congr_of_isInteriorBond hU K hx, h.second μ x hx]
        simp only [D0, Dfw, hU μ x (hb hx)]
      K_sup := h.K_sup
      K_holder := fun i x hi μ ν x' γ hμν hB hne hd hγ ↦ by
        rw [← hol_congr_of_pairBox_subset hU (by simp [squareOffsets]) hB hγ (hn hi.le hd)]
        exact h.K_holder i x hi μ ν x' γ hμν hB hne hd hγ
      ψ_sup := h.ψ_sup
      ψ_holder := fun i x hi x' γ hB hne hd hγ ↦ by
        rw [← hol_congr_of_pairBox_subset hU (by simp [siteOffsets]) hB hγ (hn hi.le hd)]
        exact h.ψ_holder i x hi x' γ hB hne hd hγ
      p_sup := h.p_sup }

/-- **(E2) reads the gauge field on the bonds of `X`** (Core `def:pair-space-layers`(ii)): the
gauges on the cubes read it on the bonds of `X` in the cubes. -/
theorem LayerGauges.congr {G : GaugeGroup N} {Br : ℝ} {Ω : ℕ → Set Torus} {j : ℕ} {X : Set Torus}
    {r : ℕ → ℝ} {U U' : Cfg} (h : LayerGauges S G Br Ω j X r U)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y) :
    LayerGauges S G Br Ω j X r U' := by
  have hD : ∀ (B : CoverBox) μ z, z ∈ {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} →
      z + Pi.single μ 1 ∈ {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} →
      U μ (ofs 0 z) = U' μ (ofs 0 z) := fun B μ z hz hz' ↦
    hU μ _ ⟨hz.2, by rw [← ofs_add_single_one]; exact hz'.2⟩
  exact ⟨fun i hi B hB ↦ (h.box_class i hi B hB).congr (hD B),
    fun B hB hΩ ↦ (h.box_top B hB hΩ).congr (hD B)⟩

/-! ### Agreeing data -/

/-- **Two data which agree on their set** (Core `def:evaluation-pairs`): the same scale, label and
set `X`, configurations and gauge fields which agree on the bonds of `X`, and second entries which
agree on the interior bonds of `X`.  The explicit conditions read the data only there
(`PairData.IsExplicit.congr`), up to the memberships on the whole lattice. -/
structure PairData.Agree (P P' : PairData S N) : Prop where
  j_eq : P.j = P'.j
  Ω_eq : P.Ω = P'.Ω
  X_eq : P.X = P'.X
  Ub : ∀ ν, ∀ y ∈ bondsOf (fineSet S P.X) ν, P.Ub ν y = P'.Ub ν y
  J : ∀ ν y, IsInteriorBond S (fineSet S P.X) ν y → P.J ν y = P'.J ν y
  U : ∀ ν, ∀ y ∈ bondsOf (fineSet S P.X) ν, P.U ν y = P'.U ν y

namespace PairData.Agree

variable {P P' P'' : PairData S N}

@[refl]
theorem refl (P : PairData S N) : P.Agree P :=
  ⟨rfl, rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[symm]
theorem symm (h : P.Agree P') : P'.Agree P := by
  obtain ⟨hj, hΩ, hX, hUb, hJ, hU⟩ := h
  refine ⟨hj.symm, hΩ.symm, hX.symm, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_⟩ <;>
    rw [← hX] at hy
  exacts [(hUb ν y hy).symm, (hJ ν y hy).symm, (hU ν y hy).symm]

@[trans]
theorem trans (h : P.Agree P') (h' : P'.Agree P'') : P.Agree P'' := by
  have hX := h.X_eq
  refine ⟨h.j_eq.trans h'.j_eq, h.Ω_eq.trans h'.Ω_eq, hX.trans h'.X_eq,
    fun ν y hy ↦ (h.Ub ν y hy).trans (h'.Ub ν y (hX ▸ hy)),
    fun ν y hy ↦ (h.J ν y hy).trans (h'.J ν y (hX ▸ hy)),
    fun ν y hy ↦ (h.U ν y hy).trans (h'.U ν y (hX ▸ hy))⟩

end PairData.Agree

/-- **Upstream's explicit conditions read the datum on its set** (Core `def:evaluation-pairs`):
they pass to an agreeing datum whose gauge field has its values in `G` and whose configuration has
its values in `G^c` on the whole lattice, for `4 L^j < N₀`. -/
theorem PairData.IsExplicit.congr [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {Q : PairSetting hG S} {ρ : StepRadii} {s : PairSize} {P P' : PairData S N}
    (h : P.IsExplicit Q ρ s) (hPP' : P.Agree P') (hN : 4 * S.L ^ P.j < SequenceAverages.N0 S)
    (hreal : ∀ μ x, P'.U μ x ∈ G.carrier) (hpair : ∀ μ x, P'.Ub μ x ∈ G.complexified) :
    P'.IsExplicit Q ρ s := by
  obtain ⟨P, Ω, X, Ub, J, U⟩ := P
  obtain ⟨j', Ω', X', Ub', J', U'⟩ := P'
  obtain ⟨rfl, rfl, rfl, hUb, hJ, hU⟩ := hPP'
  obtain ⟨hE2, A', K, ψ, p, hE⟩ := h
  exact ⟨hE2.congr hU, A', K, ψ, p, hE.congr hN hUb hJ hU hreal hpair⟩

/-- **The moves of two agreeing data agree** (Core `eq:moved-pair`): on a set `X` of the set of the
data, the moved configurations agree on the bonds of `X`, and the moved second entries on the
interior bonds of `X` (the current at an interior bond reads the configuration on the bonds of
`X`). -/
theorem PairData.Agree.move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {P P' : PairData S N}
    (h : P.Agree P') (j : ℕ) (Ω : ℕ → Set Torus) {X : Set Torus} (hX : X ⊆ P.X) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.move hG j Ω X A ψ').Agree (P'.move hG j Ω X A ψ') := by
  have hb : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, y ∈ bondsOf (fineSet S P.X) ν :=
    fun ν y hy ↦ ⟨hX hy.1, hX hy.2⟩
  have hUb : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, P.Ub ν y = P'.Ub ν y :=
    fun ν y hy ↦ h.Ub ν y (hb ν y hy)
  have hmove : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν,
      expMul (aC S) A P.Ub ν y = expMul (aC S) A P'.Ub ν y := fun ν y hy ↦ by
    simp only [expMul, hUb ν y hy]
  refine ⟨rfl, rfl, rfl, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, fun ν y hy ↦ h.U ν y (hb ν y hy)⟩
  · simp only [PairData.move, MovedPlaquette.move, hUb ν y hy]
  · simp only [PairData.move]
    rw [movedSecond_eq, movedSecond_eq,
      h.J ν y (WalkFamilies.isInteriorBond_mono (preimage_mono hX) hy),
      current_congr_interior hG hmove hy, current_congr_interior hG hUb hy]
    simp only [D0, Dfw, hUb ν y hy.1]

end WilsonLoop

end CoreLean
