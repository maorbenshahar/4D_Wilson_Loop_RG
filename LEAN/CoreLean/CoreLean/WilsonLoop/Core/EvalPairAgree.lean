module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.LAFieldConfig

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

* `CoreLean.WilsonLoop.hol_congr_of_pairBox_subset`: the transport along a shortest path of a
  pair whose box lies in `X` reads the configuration on the bonds of `X`.
* `CoreLean.WilsonLoop.ExplicitConditions.congr`, `CoreLean.WilsonLoop.LayerGauges.congr`: the
  explicit conditions and (E2) read the data on `X`.
* `CoreLean.WilsonLoop.PairData.IsExplicit.congr`: upstream's explicit conditions pass to an
  agreeing datum with the memberships on the whole lattice.
* `CoreLean.WilsonLoop.PairData.move_agree`, `CoreLean.WilsonLoop.PairData.Agree.move`: the moved
  pair over a datum reads the datum on the set of the move.
* `CoreLean.WilsonLoop.IsMoveField.congr_config`: the fields of a move read the gauge field on the
  bonds of the set of the move.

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

namespace WilsonLoop

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The transport along a shortest path of a pair whose box lies in `X` reads the configuration
on the bonds of `X`** (Core `eq:holder`), for `4|x - x'|₁ < N₀` and cells `O ∋ 0`: the path runs
in the box (`shortest_pairBox`). -/
theorem hol_congr_of_pairBox_subset {X : Set Torus} {U U' : Cfg}
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y) {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O) {x x' : Fine} (hB : pairBox S O hO x x' ⊆ X)
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hn : 4 * d1 x x' < SequenceAverages.N0 S) : U.hol γ = U'.hol γ :=
  RetainedUnit.hol_congr U U' γ fun b hb ↦ val_congr_of_ends (fun μ x hx ↦ hU μ x hx)
    ⟨hB (shortest_pairBox S hO h0 hγ hn b hb).1, hB (shortest_pairBox S hO h0 hγ hn b hb).2⟩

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
        rw [← hol_congr_of_pairBox_subset hU _ (by simp [squareOffsets]) hB hγ (hn hi.le hd)]
        exact h.K_holder i x hi μ ν x' γ hμν hB hne hd hγ
      ψ_sup := h.ψ_sup
      ψ_holder := fun i x hi x' γ hB hne hd hγ ↦ by
        rw [← hol_congr_of_pairBox_subset hU _ (by simp [siteOffsets]) hB hγ (hn hi.le hd)]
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

/-! ### The sizes of the fields of a move read the gauge field on the domain -/

/-- **The terms of a restricted Hölder number read the data at the pairs counted**: two
configurations with the same transports along the shortest paths of the pairs counted, and
components with the same values at their ends, give the same terms. -/
theorem holderTermsOn_congr {n : ℕ} [NeZero n] {ι : Type*} {L j : ℕ} {U U' : Config N n} {β : ℝ}
    {f f' : ι → Site n → Matrix (Fin N) (Fin N) ℂ} {P : ι → Site n → Site n → Prop}
    (h : ∀ i x x' γ, P i x x' → d1 x x' ≤ L ^ j → IsShortest x x' γ →
      U.hol γ = U'.hol γ ∧ f i x = f' i x ∧ f i x' = f' i x') :
    holderTermsOn L j U β f P = holderTermsOn L j U' β f' P := by
  ext t
  constructor <;> rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩ <;>
    obtain ⟨e1, e2, e3⟩ := h i x x' γ hP hd hγ <;>
    exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩

/-- `‖ψ‖^{(j)}_{β,X}` reads the configuration on the bonds of `X`, for `4 L^j < N₀`. -/
theorem holder0On_congr_config {X : Set Torus} {j : ℕ} {U U' : Cfg} {β : ℝ}
    (ψ : Form0 N (SequenceAverages.N0 S)) (hN : 4 * S.L ^ j < SequenceAverages.N0 S)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y) :
    holder0On S X j U β ψ = holder0On S X j U' β ψ := by
  unfold holder0On holderNormOn
  rw [holderTermsOn_congr fun _ x x' γ hB hd hγ ↦ ⟨hol_congr_of_pairBox_subset hU _
    (by simp [siteOffsets]) hB hγ ((Nat.mul_le_mul_left 4 hd).trans_lt hN), rfl, rfl⟩]

/-- **The fields of a move read the gauge field on the bonds of `X`** (Core `eq:shift-domain`),
for `4 (L^n + 2) < N₀` (`FieldBounds.congr_config`). -/
theorem IsMoveField.congr_config [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {Q : PairSetting hG S} {n : ℕ} {X : Set Torus} {U U' : Cfg} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hm : IsMoveField Q n X U h A ψ')
    (hN : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = U' ν y) : IsMoveField Q n X U' h A ψ' :=
  ⟨hm.form_mem, hm.fun_mem, hm.form.congr_config hN hU, hm.fun_sup,
    holder0On_congr_config (j := n) ψ' (by omega) hU ▸ hm.fun_holder⟩

/-- The fields of a move of a size are fields of a move of every larger size. -/
theorem IsMoveField.mono [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S}
    {n : ℕ} {X : Set Torus} {U : Cfg} {h h' : ℝ} {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hm : IsMoveField Q n X U h A ψ') (hh : h ≤ h') : IsMoveField Q n X U h' A ψ' :=
  ⟨hm.form_mem, hm.fun_mem, ⟨hm.form.sup.trans hh, hm.form.grad.trans hh, hm.form.holder.trans hh⟩,
    hm.fun_sup.trans hh, hm.fun_holder.trans hh⟩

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

/-- **The moved pair over a datum reads the datum on the set of the move** (Core
`eq:moved-pair`): two data whose configurations and gauge fields agree on the bonds of `X`, and
whose second entries agree on the interior bonds of `X`, have agreeing moves on `X` (the current at
an interior bond reads the configuration on the bonds of `X`). -/
theorem PairData.move_agree [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {P P' : PairData S N}
    (j : ℕ) (Ω : ℕ → Set Torus) {X : Set Torus} (A : Forms) (ψ' : Form0 N (SequenceAverages.N0 S))
    (hUb : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, P.Ub ν y = P'.Ub ν y)
    (hJ : ∀ ν y, IsInteriorBond S (fineSet S X) ν y → P.J ν y = P'.J ν y)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, P.U ν y = P'.U ν y) :
    (P.move hG j Ω X A ψ').Agree (P'.move hG j Ω X A ψ') := by
  have hmove : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν,
      expMul (aC S) A P.Ub ν y = expMul (aC S) A P'.Ub ν y := fun ν y hy ↦ by
    simp only [expMul, hUb ν y hy]
  refine ⟨rfl, rfl, rfl, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, hU⟩
  · simp only [PairData.move, MovedPlaquette.move, hUb ν y hy]
  · simp only [PairData.move]
    rw [movedSecond_eq, movedSecond_eq, hJ ν y hy, current_congr_interior hG hmove hy,
      current_congr_interior hG hUb hy]
    simp only [D0, Dfw, hUb ν y hy.1]

/-- **The moves of two agreeing data agree** (Core `eq:moved-pair`), on every set `X` of the set
of the data (`PairData.move_agree`). -/
theorem PairData.Agree.move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {P P' : PairData S N}
    (h : P.Agree P') (j : ℕ) (Ω : ℕ → Set Torus) {X : Set Torus} (hX : X ⊆ P.X) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.move hG j Ω X A ψ').Agree (P'.move hG j Ω X A ψ') :=
  PairData.move_agree hG j Ω A ψ' (fun ν y hy ↦ h.Ub ν y ⟨hX hy.1, hX hy.2⟩)
    (fun ν y hy ↦ h.J ν y (WalkFamilies.isInteriorBond_mono (preimage_mono hX) hy))
    fun ν y hy ↦ h.U ν y ⟨hX hy.1, hX hy.2⟩

end WilsonLoop

end CoreLean
