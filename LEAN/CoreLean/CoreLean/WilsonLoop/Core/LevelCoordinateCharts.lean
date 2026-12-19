import CoreLean.WilsonLoop.Core.LevelNormalisationFibreIntegrand
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartSubtype

/-!
# The cells of the top lattice as fundamental domains of the coordinates of a step

Supplement `S-sec:symbols` ("Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"), for the operators of the
normalisation `Z^{(j)}` of the step `j + 1`: on the torus `𝕋_m` of the chain for the step `n + 1`,
the translations of the top lattice `T^{(n+1)}` act on the coordinates of the step, the bonds
`𝖼(𝕋)` of `T^{(j+1)}` and the star bonds `𝖻^*(𝕋)` of `T^{(j)}`, through their reading on
`T^{(j+1)}` (`levelTranslationHom`, `CoordinateSets.coarseAddAction`,
`CoordinateSets.starAddAction`).  The fibres of the operators on these coordinates, the map of the
central bonds and the form `Γ` (`levelCentralOperator`, `levelGammaOperator`), are read on charts
of these actions whose cells do not depend on `m`, as the fibres of the operators of the cosets are
read on `towerBondChart`.

* The bonds `𝖼(𝕋)` are all the bonds of `T^{(j+1)}` (`coarse_levelSets`), so their chart is the
  chart of the bonds of the cells of `T^{(n+1)}` (`Scales.cellChart`,
  `AddAction.FundamentalChart.prodSnd`) restricted to `𝖼(𝕋)`
  (`AddAction.FundamentalChart.subtype`), with the cell `Fin 4 × (Fin 4 → Fin (L^{n-j}))`.
* The star bonds `𝖻^*(𝕋)` are the bonds of the fine lattice `L · T^{(j+1)} = T^{(j)}` which are not
  central (`mem_starBonds_levelSets_iff`), and the translations act on them through `L ψ`.  The
  chart of `T^{(n+1)}` on the sites of `T^{(j)}` (`Scales.cellChart`), read on `L · T^{(j+1)}`
  along `L ψ_{j+1} = ψ_j` (`Scales.cast_scaleSite_cellCentreHom_succ`), gives the chart of the
  fine sites (`levelFineSiteChart`); a bond `(μ, L ψ a + o)` with the offset `o ∈ ℤ⁴` from the
  centre of the cell is central iff `o ≡ ⌊L/2⌋ e_μ` modulo `L`
  (`exists_unitCentralBond_eq_iff`), which is read on the cell (`IsCentralCellBond`).  So the chart
  of the star bonds (`levelStarChart`) has the cell of the bonds of a cell of `T^{(n+1)}` in
  `T^{(j)}` which are not central.

The actions on the bonds and on the star bonds are instances in the scope `LevelAction`.

## Main definitions

* `scaleSiteHom r`: the inclusion `y ↦ r y` of the lattices, as an additive map.
* `IsCentralCellBond L s`: the central bonds of the blocks of side `L` in a cell of side `s`.
* `ZeroCouplingSetting.levelCoarseAction`, `ZeroCouplingSetting.levelStarAction`: the actions of
  `T^{(n+1)}` on the bonds `𝖼(𝕋)` and on the star bonds `𝖻^*(𝕋)`.
* `ZeroCouplingSetting.levelCoarseChart`, `ZeroCouplingSetting.levelStarChart`: their charts;
  `coe_levelCoarseChart_equiv_apply`, `coe_levelStarChart_equiv_apply`: their values.
* `ZeroCouplingSetting.levelFineSiteChart`: the chart of the sites of the fine lattice of a step.

## Main statements

* `exists_unitCentralBond_eq_iff`: the central bonds in the integer coordinates of the blocks.
* `Scales.cast_scaleSite_cellCentreHom_succ`: `L ψ_{j+1} = ψ_j`.
* `ZeroCouplingSetting.coarse_levelSets`: `𝖼(𝕋)` is the set of all the bonds of `T^{(j+1)}`;
  `ZeroCouplingSetting.mem_starBonds_levelSets_iff`: `𝖻^*(𝕋)` is that of the bonds of `T^{(j)}`
  which are not central.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-prop:one-loop-window` (Step 2).
-/

open AddAction Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The central bonds in the coordinates of the cells -/

/-- **The inclusion `y ↦ r y` of a lattice into the lattice with `r` times as many sites per side**
(`scaleSite`), as an additive map. -/
def scaleSiteHom (r : ℕ) {n : ℕ} [NeZero n] : Site n →+ Site (r * n) where
  toFun := scaleSite r
  map_zero' := scaleSite_zero r
  map_add' := scaleSite_add r

@[simp]
theorem scaleSiteHom_apply (r : ℕ) {n : ℕ} [NeZero n] (y : Site n) :
    scaleSiteHom r y = scaleSite r y :=
  rfl

/-- **The central bonds in integer coordinates** (Core `def:step-setting`(ii)): for blocks of side
`L`, the bond `(μ, L y + z)` of the fine lattice, `z ∈ ℤ⁴`, is the central bond `b_0(c)` of a
bond `c` of the block lattice iff `z ≡ ⌊L/2⌋ e_μ` modulo `L`. -/
theorem exists_unitCentralBond_eq_iff {L m : ℕ} [NeZero m] (μ : Fin 4) (y : Site m)
    (z : Fin 4 → ℤ) :
    (∃ c : Fin 4 × Site m,
        unitCentralBond L c = (μ, scaleSite L y + fun σ ↦ (z σ : ZMod (L * m)))) ↔
      ∀ σ, (L : ℤ) ∣ z σ - ((if σ = μ then L / 2 else 0 : ℕ) : ℤ) := by
  constructor
  · rintro ⟨c, hc⟩ σ
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hc
    have h₃ := congrArg (ZMod.castHom (dvd_mul_right L m) (ZMod L)) (congrFun h₂ σ)
    -- read modulo `L`, where the centres `L y` of the blocks vanish
    simp only [unitCentralBond_snd_apply, blockCtr, scaleSite, Pi.add_apply, map_add,
      Nat.cast_mul, map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul,
      zero_add] at h₃
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← h₃, show c.1 = μ from h₁, sub_self]
  · intro h
    choose k hk using h
    refine ⟨(μ, y + fun σ ↦ (k σ : ZMod m)), Prod.ext rfl (funext fun σ ↦ ?_)⟩
    have hb : (blockCtr L ((y + fun σ ↦ (k σ : ZMod m)) σ) : ZMod (L * m)) =
        ((L * ((y σ).val + k σ) : ℤ) : ZMod (L * m)) :=
      blockCtr_eq_intCast rfl (by push_cast; rw [ZMod.natCast_zmod_val]; rfl)
    rw [unitCentralBond_snd_apply, hb]
    simp only [Pi.add_apply, scaleSite, show z σ = _ + L * k σ from eq_add_of_sub_eq' (hk σ)]
    push_cast
    ring

/-- **A bond of a cell is central**: in the cell `Fin 4 × (Fin 4 → Fin s)` of the bonds of a
cell of side `s` of a lattice of blocks of side `L`, with the offsets `blockOffset s t` from the
centre of the cell, the bond `(μ, t)` is a central bond of the blocks iff
`blockOffset s t ≡ ⌊L/2⌋ e_μ` modulo `L` (`exists_unitCentralBond_eq_iff`), when the centre of the
cell is the centre of a block. -/
def IsCentralCellBond (L s : ℕ) (d : Fin 4 × (Fin 4 → Fin s)) : Prop :=
  ∀ σ, (L : ℤ) ∣ blockOffset s (d.2 σ) - ((if σ = d.1 then L / 2 else 0 : ℕ) : ℤ)

/-! ### The centres of the cells on the fine lattice of a step -/

/-- **The centres of the cells of `T^{(i)}` on `T^{(j)}` are `L` times those on `T^{(j+1)}`**:
`L ψ_{j+1}(a) = ψ_j(a)` (`cellCentreHom`), the lattices `L · T^{(j+1)}` and `T^{(j)}` being
identified along `L N_{j+1} = N_j` (`up_cast_cellCentreHom_succ`). -/
theorem Scales.cast_scaleSite_cellCentreHom_succ (S : Scales) {i j : ℕ} (hji : j + 1 ≤ i)
    (hi : i ≤ S.k) (a : Site (S.cellNum i)) :
    (scaleSite S.L (S.cellCentreHom hji hi a)).cast (S.L_mul_cellNum_succ (by omega)) =
      S.cellCentreHom (Nat.le_of_succ_le hji) hi a := by
  have hL : S.L * S.cellNum (j + 1) = S.cellNum j := S.L_mul_cellNum_succ (by omega)
  have hj : S.cellNum j = MultiscaleAverages.nn S.blockRadius S.mT S.k j :=
    S.cellNum_eq_nn (by omega)
  have h := S.up_cast_cellCentreHom_succ hji hi a
  rw [S.up_cast_eq_cast_scaleSite (hji.trans hi) _ (hL.trans hj), ← Site.cast_cast hL hj] at h
  exact Site.cast_injective _ h

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The coordinates `𝖼(𝕋)` of a step are all the bonds of `T^{(j+1)}`**
(`coarse_torusUnitData`). -/
theorem coarse_levelSets (n m j : ℕ) (hj : j ≤ n) : (P.levelSets n m j hj).coarse = univ :=
  coarse_torusUnitData G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj) 1

/-- **The action of the top lattice `T^{(n+1)}` on the bonds `𝖼(𝕋)` of the step `j + 1`**:
`a +ᵥ c = c + ψ a`, through the reading `ψ` of its translations on `T^{(j+1)}`
(`levelTranslationHom`, `CoordinateSets.coarseAddAction`). -/
abbrev levelCoarseAction (n m j : ℕ) (hj : j ≤ n) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (P.levelSets n m j hj).coarse :=
  (P.levelSets n m j hj).coarseAddAction (P.isTranslationInvariant_levelSets n m j hj)
    (P.levelTranslationHom n m j)

/-- **The cells of the top lattice as fundamental domains of the bonds `𝖼(𝕋)` of the step
`j + 1`** (Supplement `S-sec:symbols`, "Symbols"): on the torus `𝕋_m` of the chain for the step
`n + 1`, the chart `(a, (μ, t)) ↦ (μ, ψ a + t - (L^{n-j} - 1)/2)` of the action of `T^{(n+1)}`
(`levelCoarseAction`), with the cell `Fin 4 × (Fin 4 → Fin (L^{n-j}))` of the bonds of `T^{(j+1)}`
in a cell of `T^{(n+1)}`, independent of `m`: the chart of the bonds of the cells
(`Scales.cellChart`) restricted to `𝖼(𝕋)`, which is all the bonds (`coarse_levelSets`). -/
def levelCoarseChart (n m j : ℕ) (hj : j ≤ n) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) (P.levelSets n m j hj).coarse _
      (P.levelCoarseAction n m j hj) :=
  letI := AddAction.compHom (Site ((P.chainScales n m).cellNum (j + 1)))
    ((P.chainScales n m).cellCentreHom (Nat.succ_le_succ hj)
      (P.succ_le_chainScales_k m (Fin.last n)))
  letI := AddAction.prodSnd (M := Site ((P.chainScales n m).cellNum (n + 1)))
    (α := Fin 4) (β := Site ((P.chainScales n m).cellNum (j + 1)))
  letI := P.levelCoarseAction n m j hj
  ((((P.chainScales n m).cellChart (Nat.succ_le_succ hj)
      (P.succ_le_chainScales_k m (Fin.last n))).prodSnd (Fin 4)).subtype
    (· ∈ (P.levelSets n m j hj).coarse) (fun _ ↦ True)
    (fun _ _ ↦ by simp only [coarse_levelSets, mem_univ])
    (fun g c ↦ Prod.ext rfl <| by
      change c.1.2 + P.levelTranslationHom n m j g = _ + c.1.2
      rw [P.levelTranslationHom_of_le hj, add_comm])).congrCell
    ((Equiv.subtypeUnivEquiv fun _ ↦ trivial).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ ↦
        finCongr (by rw [chainScales_L, Nat.succ_sub_succ]))))

/-- **The chart of the bonds `𝖼(𝕋)`**: `(a, (μ, t)) ↦ (μ, ψ a + t - (L^{n-j} - 1)/2)`. -/
@[simp]
theorem coe_levelCoarseChart_equiv_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (d : Fin 4 × (Fin 4 → Fin (L ^ (n - j)))) :
    letI := P.levelCoarseAction n m j hj
    ((P.levelCoarseChart n m j hj).equiv (a, d) :
        Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) =
      (d.1, P.levelTranslationHom n m j a + fun μ ↦
        (blockOffset (L ^ (n - j)) (d.2 μ) : ZMod ((P.chainScales n m).cellNum (j + 1)))) := by
  refine Prod.ext rfl ?_
  simp only [levelCoarseChart, FundamentalChart.congrCell_equiv_apply,
    FundamentalChart.coe_subtype_equiv_apply, FundamentalChart.prodSnd_equiv_apply,
    Scales.cellChart_equiv_apply, P.levelTranslationHom_of_le hj]
  congr 1
  funext μ
  simp only [blockOffset, chainScales_L, Nat.succ_sub_succ]
  rfl

/-! ### The chart of the star bonds -/

/-- **The coordinates `𝖻^*(𝕋)` of a step are all the bonds of `T^{(j)}` but the central ones**
(`fine_torusUnitData`, `coarse_torusUnitData`). -/
theorem mem_starBonds_levelSets_iff (n m j : ℕ) (hj : j ≤ n)
    (b : Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    b ∈ (P.levelSets n m j hj).starBonds ↔ ¬∃ c, unitCentralBond (P.chainScales n m).L c = b := by
  have hf : (P.levelSets n m j hj).fine = univ :=
    fine_torusUnitData G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
      (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj) 1
  simp only [CoordinateSets.mem_starBonds, hf, coarse_levelSets, mem_univ, true_and, ne_eq,
    not_exists, forall_const]

/-- **The translations of the top lattice `T^{(n+1)}` on the sites of the fine lattice of the step
`j + 1`**: `a ↦ L ψ a`, the centre of the cell of `a` read on `T^{(j+1)}`
(`levelTranslationHom`), and then on the fine lattice `L · T^{(j+1)} = T^{(j)}` of the step. -/
abbrev levelFineSiteHom (n m j : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+
      Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)) :=
  (scaleSiteHom _).comp (P.levelTranslationHom n m j)

/-- **The cells of the top lattice as fundamental domains of the fine lattice of a step**: the chart
`(a, t) ↦ L ψ a + t - (L^{n+1-j} - 1)/2` of the translations `levelFineSiteHom` of `T^{(n+1)}` on
the sites of `L · T^{(j+1)} = T^{(j)}`, with the cell `Fin 4 → Fin (L^{n+1-j})`, independent of
`m`: the chart of `T^{(n+1)}` acting on `T^{(j)}` (`Scales.cellChart`), along
`L ψ_{j+1} = ψ_j` (`Scales.cast_scaleSite_cellCentreHom_succ`). -/
def levelFineSiteChart (n m j : ℕ) (hj : j ≤ n) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 → Fin (L ^ (n + 1 - j)))
      (Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) _
      (AddAction.compHom _ (P.levelFineSiteHom n m j)) :=
  FundamentalChart.ofAddMonoidHom (P.levelFineSiteHom n m j)
    (fun (t : Fin 4 → Fin ((P.chainScales n m).L ^ (n + 1 - j))) μ ↦ (blockOffset _ (t μ) :
      ZMod ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))) <| by
    have hk : n + 1 ≤ (P.chainScales n m).k := P.le_chainScales_k m le_rfl
    have hL := (P.chainScales n m).L_mul_cellNum_succ (j := j) (by rw [chainScales_k]; omega)
    let := AddAction.compHom (Site ((P.chainScales n m).cellNum j))
      ((P.chainScales n m).cellCentreHom (i := n + 1) (j := j) (by omega) hk)
    have e : (fun p : Site ((P.chainScales n m).cellNum (n + 1)) ×
        (Fin 4 → Fin ((P.chainScales n m).L ^ (n + 1 - j))) ↦
          P.levelFineSiteHom n m j p.1 + fun μ ↦ (blockOffset _ (p.2 μ) :
          ZMod ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))) =
        Site.castAddEquiv hL.symm ∘
          ((P.chainScales n m).cellChart (i := n + 1) (j := j) (by omega) hk).equiv := by
      funext p
      rw [Function.comp_apply, Site.castAddEquiv_apply, Scales.cellChart_equiv_apply,
        Site.cast_add, ← (P.chainScales n m).cast_scaleSite_cellCentreHom_succ
          (Nat.succ_le_succ hj) hk, Site.cast_cast, Site.cast_rfl, Site.cast_intCast,
        AddMonoidHom.comp_apply, P.levelTranslationHom_of_le hj]
      rfl
    have hb := (Site.castAddEquiv hL.symm).bijective.comp
      ((P.chainScales n m).cellChart (i := n + 1) (j := j) (by omega) hk).equiv.bijective
    rw [← e] at hb
    exact hb

/-- **The chart of the fine lattice of a step**: `(a, t) ↦ L ψ a + t - (L^{n+1-j} - 1)/2`. -/
theorem levelFineSiteChart_equiv_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (t : Fin 4 → Fin (L ^ (n + 1 - j))) :
    letI := AddAction.compHom (Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))
      (P.levelFineSiteHom n m j)
    (P.levelFineSiteChart n m j hj).equiv (a, t) =
      scaleSite _ (P.levelTranslationHom n m j a) + fun μ ↦
        (blockOffset (L ^ (n + 1 - j)) (t μ) : ZMod _) :=
  rfl

/-- **The action of the top lattice `T^{(n+1)}` on the star bonds `𝖻^*(𝕋)` of the step `j + 1`**:
`a +ᵥ b = b + L ψ a`, through the reading `ψ` of its translations on `T^{(j+1)}`
(`levelTranslationHom`, `CoordinateSets.starAddAction`). -/
abbrev levelStarAction (n m j : ℕ) (hj : j ≤ n) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (P.levelSets n m j hj).starBonds :=
  (P.levelSets n m j hj).starAddAction (P.isTranslationInvariant_levelSets n m j hj)
    (P.levelTranslationHom n m j)

/-- **The cells of the top lattice as fundamental domains of the star bonds `𝖻^*(𝕋)` of the step
`j + 1`** (Supplement `S-sec:symbols`, "Cosets", "Symbols"): on the torus `𝕋_m` of the chain for
the step `n + 1`, the chart `(a, (μ, t)) ↦ (μ, L ψ a + t - (L^{n+1-j} - 1)/2)` of the action of
`T^{(n+1)}` (`levelStarAction`), with the cell of the bonds `(μ, t)` of a cell of `T^{(n+1)}` in
`T^{(j)}` which are not central (`IsCentralCellBond`), independent of `m`: the chart of the bonds
of the cells (`levelFineSiteChart`, `AddAction.FundamentalChart.prodSnd`) restricted to the star
bonds (`AddAction.FundamentalChart.subtype`), which are the bonds that are not central
(`mem_starBonds_levelSets_iff`, `exists_unitCentralBond_eq_iff`). -/
def levelStarChart (n m j : ℕ) (hj : j ≤ n) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d}
      (P.levelSets n m j hj).starBonds _ (P.levelStarAction n m j hj) :=
  letI := AddAction.compHom (Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))
    (P.levelFineSiteHom n m j)
  letI := AddAction.prodSnd (M := Site ((P.chainScales n m).cellNum (n + 1))) (α := Fin 4)
    (β := Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)))
  letI := P.levelStarAction n m j hj
  ((P.levelFineSiteChart n m j hj).prodSnd (Fin 4)).subtype
    (· ∈ (P.levelSets n m j hj).starBonds) (fun d ↦ ¬IsCentralCellBond L _ d)
    (fun a d ↦ by
      rw [mem_starBonds_levelSets_iff, FundamentalChart.prodSnd_equiv_apply,
        levelFineSiteChart_equiv_apply, exists_unitCentralBond_eq_iff]
      rfl)
    (fun g b ↦ Prod.ext rfl <| by
      change b.1.2 + scaleSite _ (P.levelTranslationHom n m j g) = _ + b.1.2
      exact add_comm _ _)

/-- **The chart of the star bonds**: `(a, (μ, t)) ↦ (μ, L ψ a + t - (L^{n+1-j} - 1)/2)`. -/
@[simp]
theorem coe_levelStarChart_equiv_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : {d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) // ¬IsCentralCellBond L _ d}) :
    letI := P.levelStarAction n m j hj
    ((P.levelStarChart n m j hj).equiv (a, d) :
        Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) =
      (d.1.1, scaleSite _ (P.levelTranslationHom n m j a) + fun μ ↦
        (blockOffset (L ^ (n + 1 - j)) (d.1.2 μ) : ZMod _)) :=
  rfl

end ZeroCouplingSetting

/-! The actions of the top lattice on the coordinates of the steps
(`ZeroCouplingSetting.levelCoarseAction`, `ZeroCouplingSetting.levelStarAction`) are instances in
the scope `LevelAction`. -/

namespace LevelAction

attribute [scoped instance] ZeroCouplingSetting.levelCoarseAction
  ZeroCouplingSetting.levelStarAction

end LevelAction

end CoreLean.WilsonLoop
