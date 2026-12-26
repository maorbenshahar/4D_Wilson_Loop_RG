module

public import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.ReferenceBondStencil
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# Stencils of the chain from one reference torus

An operator of the step `n + 1` on the torus `𝕋_m` of the chain which depends on the fine field `z`
through `e^{iz}` and reads a bounded box about each cell of `T^{(n+1)}` is a decimated bond-local
stencil in `z`, with the coefficients of the same operator on one reference torus `𝕋_{m'}` whose
sides exceed twice the box (`isDecimatedBondLocalStencil_of_reference`).  The comparison of the two
tori has two inputs which do not depend on the operator:

* the fields: the field on the reference torus is read at the signed representatives about the
  centre of a cell of `𝕋_m`, so the two configurations agree on the box;
* the argument: its values on the two tori are related in the charts of the cells, so they agree at
  all the points of the box, by the decomposition of an offset into a cell and an offset in the cell
  (`exists_piValMinAbs_mul_add_blockOffset`).

The vertices of such an operator at the Bloch waves then have symbols along the chain.

## Main statements

* `ZeroCouplingSetting.agreeOn_expField_reference`: the agreement of the configurations.
* `ZeroCouplingSetting.towerChart_reference_agree`,
  `ZeroCouplingSetting.towerBondChart_reference_agree`,
  `ZeroCouplingSetting.levelBondChart_reference_agree`: the agreement of the arguments, on the
  sites and on the bonds of a level.
* `ZeroCouplingSetting.exists_towerBondChart_ofs_eq`,
  `ZeroCouplingSetting.single_towerBondChart_reference`: the cell of a bond at a bounded
  displacement, and the forms concentrated at one bond on two tori.
* `ZeroCouplingSetting.hasStencilBlochVertexSymbolsAlong_of_reference`: the symbols of the
  vertices, for a field on the bonds of a level.

## References

Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' i j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The configurations of a field and of its reading on a reference torus agree on a box**
(Supplement `S-sec:symbols`, "Symbols"): the field on `𝕋_{m'}` has at `x` the value of `b` at the
signed representative of `x` from the centre of the cell `a` of `𝕋_m`.  Only the reference torus
has to contain the box without overlap. -/
theorem agreeOn_expField_reference {R : ℕ} (hR : 2 * R < P.levelSize n m' 0)
    (b : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    AgreeOn (expField h𝔤 1 b).toConfig
      (expField h𝔤 1 fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
        b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))).toConfig
      (P.towerTranslationHom n m 0 a) (P.towerTranslationHom n m' 0 0) R := by
  intro v hv μ
  have he : ZMod.piValMinAbs (fun i ↦ (v i : ZMod (P.levelSize n m' 0))) = v :=
    ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
  simp [ofs, he, expField_apply, GField.toConfig_apply]

/-- The cell at the integer displacement `p` from `a` reads the offset `s p + o(t)` from its
centre, `s = L^{n+1-j}` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem towerChart_equiv_ofs (hj : j ≤ n + 1) (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (p : Fin 4 → ℤ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) :
    (P.towerChart n m j hj).equiv (ofs a p, t) =
      ofs (P.towerTranslationHom n m j a)
        fun i ↦ ((L ^ (n + 1 - j) : ℕ) : ℤ) * p i + blockOffset _ (t i) := by
  simp only [towerChart_equiv_apply, Site.cast_intCast, ofs, map_add,
    P.towerTranslationHom_intCast hj, add_assoc]
  refine congrArg (_ + ·) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, Int.cast_add, Nat.cast_pow]

/-- The translation of `T^{(n+1)}` by `k` cells is the displacement by `L^{n+1-i} k` of the level
`i` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem ofs_towerTranslationHom_ofs (hi : i ≤ n + 1)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (k v : Fin 4 → ℤ) :
    ofs (P.towerTranslationHom n m i (ofs a k)) v =
      ofs (P.towerTranslationHom n m i a) fun μ ↦ ((L ^ (n + 1 - i) : ℕ) : ℤ) * k μ + v μ := by
  simp only [ofs, map_add, P.towerTranslationHom_intCast hi, add_assoc]
  refine congrArg (_ + ·) (funext fun μ ↦ ?_)
  simp only [Pi.add_apply, Int.cast_add, Nat.cast_pow]

/-- A bond at the displacement `v` from the centre of the cell `p` is in a cell at a bounded
displacement from `p` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem exists_towerBondChart_ofs_eq (hi : i ≤ n + 1) {R : ℕ}
    (p : Site ((P.chainScales n m).cellNum (n + 1)))
    {v : Fin 4 → ℤ} (hv : ∀ ν, |v ν| ≤ (R : ℤ)) (μ : Fin 4) :
    ∃ (q : Fin 4 → ℤ) (t : Fin 4 → Fin (L ^ (n + 1 - i))),
      (∀ ν, |q ν| ≤ ((R + L ^ (n + 1 - i) : ℕ) : ℤ)) ∧
        (P.towerBondChart n m i hi).equiv (ofs p q, (μ, t)) =
          (μ, ofs (P.towerTranslationHom n m i p) v) := by
  choose q t hq hb using fun ν ↦
    exists_eq_mul_add_blockOffset (s := L ^ (n + 1 - i)) (pow_pos P.odd_L.pos _) (v ν)
  refine ⟨q, t, fun ν ↦ (hb ν).trans ?_, ?_⟩
  · push_cast
    exact add_le_add (hv ν) le_rfl
  · simp only [towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply]
    exact Prod.ext rfl ((P.towerChart_equiv_ofs hi p q t).trans
      (congrArg (ofs _) (funext fun ν ↦ (hq ν).symm)))

/-- **Functions on the sites of a level related in the charts of the cells agree on a box**
(Supplement `S-sec:symbols`, "Cosets", "Symbols"): if `g` on the reference torus `𝕋_{m'}` has on
the cell `p` the values of `f` on the cell of `𝕋_m` at the signed representative of `p` from `a`,
then `g` about `0` and `f` about `a` have the same values at the offsets bounded by `R`. -/
theorem towerChart_reference_agree (hj : j ≤ n + 1) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} {f : Site (P.levelSize n m j) → E}
    {g : Site (P.levelSize n m' j) → E}
    (hg : ∀ p t, g ((P.towerChart n m' j hj).equiv (p, t)) =
      f ((P.towerChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), t)))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) :
    g (ofs (P.towerTranslationHom n m' j 0) v) = f (ofs (P.towerTranslationHom n m j a) v) := by
  obtain ⟨p, t, hp, hp'⟩ :=
    exists_piValMinAbs_mul_add_blockOffset (pow_pos P.odd_L.pos _) hR v hv
  have h := hg (ofs 0 p) t
  rwa [show ZMod.piValMinAbs (ofs (0 : Site ((P.chainScales n m').cellNum (n + 1))) p) = p by
      simpa only [ofs, zero_add] using hp', towerChart_equiv_ofs, towerChart_equiv_ofs,
    ← funext hp] at h

/-- **Functions on the bonds of a level related in the charts of the cells agree on a box**: the
form of `towerChart_reference_agree` for the `1`-forms, component by component. -/
theorem towerBondChart_reference_agree (hj : j ≤ n + 1) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} {f : Fin 4 × Site (P.levelSize n m j) → E}
    {g : Fin 4 × Site (P.levelSize n m' j) → E}
    (hg : ∀ p d, g ((P.towerBondChart n m' j hj).equiv (p, d)) =
      f ((P.towerBondChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) (μ : Fin 4) :
    g (μ, ofs (P.towerTranslationHom n m' j 0) v) = f (μ, ofs (P.towerTranslationHom n m j a) v) :=
  P.towerChart_reference_agree hj hR (f := fun x ↦ f (μ, x)) (g := fun x ↦ g (μ, x))
    (fun p t ↦ hg p (μ, t)) hv

open scoped LevelAction in
/-- **Functions on the bonds of the unit lattice of a level related in the charts of the cells agree
on a box**: `towerBondChart_reference_agree` read on the lattice `T^{(j)}` of the step `j + 1`
(`levelBondChart_eq_map_towerBondChart`). -/
theorem levelBondChart_reference_agree (hj : j ≤ n) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {f : Fin 4 × Site (P.levelFineSize n m j) → E} {g : Fin 4 × Site (P.levelFineSize n m' j) → E}
    (hg : ∀ p d, g ((P.levelBondChart n m' j hj).equiv (p, d)) =
      f ((P.levelBondChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) (μ : Fin 4) :
    g (μ, ofs (P.levelFineSiteHom n m' j 0) v) = f (μ, ofs (P.levelFineSiteHom n m j a) v) := by
  have hcast (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) :
      (ofs (P.towerTranslationHom n l j x) v).cast (P.levelSize_eq_L_mul_cellNum n l j hj) =
        ofs (P.levelFineSiteHom n l j x) v := by
    unfold ofs
    rw [Site.cast_add, P.cast_towerTranslationHom hj, Site.cast_intCast]
  have h := P.towerBondChart_reference_agree (hj.trans n.le_succ) hR (a := a)
    (f := fun b ↦ f (b.1, b.2.cast (P.levelSize_eq_L_mul_cellNum n m j hj)))
    (g := fun b ↦ g (b.1, b.2.cast (P.levelSize_eq_L_mul_cellNum n m' j hj)))
    (fun p d ↦ by
      have h := hg p d
      simp only [levelBondChart_eq_map_towerBondChart] at h
      exact h) hv μ
  simpa only [hcast] using h

/-- A form concentrated at a bond of the cell `a` is read on a torus which is not larger as the form
concentrated at the same bond of the cell `0`. -/
theorem single_towerBondChart_reference (hi : i ≤ n + 1)
    (hm : (P.chainScales n m').cellNum (n + 1) ≤ (P.chainScales n m).cellNum (n + 1))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))))
    (X : LieSpace G.lieInput_of_compactSpace) (p : Site ((P.chainScales n m').cellNum (n + 1)))
    (d' : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) :
    (PiLp.single 2 ((P.towerBondChart n m' i hi).equiv (0, d)) X :
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m' i))).ofLp
          ((P.towerBondChart n m' i hi).equiv (p, d')) =
      (PiLp.single 2 ((P.towerBondChart n m i hi).equiv (a, d)) X :
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i))).ofLp
          ((P.towerBondChart n m i hi).equiv (ofs a (ZMod.piValMinAbs p), d')) := by
  have hp : p = 0 ↔ ofs a (ZMod.piValMinAbs p) = a := by
    constructor
    · rintro rfl
      funext ν
      simp [ofs, ZMod.piValMinAbs]
    · intro h
      funext ν
      have h1 := congrFun h ν
      simp only [ofs, Pi.add_apply, add_eq_left, ZMod.piValMinAbs] at h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      have h2 := ZMod.natAbs_valMinAbs_le (p ν)
      have h3 : 0 < (P.chainScales n m').cellNum (n + 1) := Nat.pos_of_neZero _
      have h4 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; omega)
      exact (ZMod.valMinAbs_eq_zero _).1 h4
  rw [PiLp.ofLp_single, PiLp.ofLp_single, Pi.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, hp]

section Symbols

variable {D D' V₀ W₀ V' W' : Type*} [Fintype D] [Finite D'] [DecidableEq D]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W'] {Y Y' : ℕ → Type*}
  [∀ m, Fintype (Y m)] [∀ m, Fintype (Y' m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
  {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
  {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}

/-- **The vertices of a family with one reference stencil have symbols along the chain**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`).  Let the operators `A_m(z)` of a
field `z` on the bonds of the level `j ≤ n + 1` of the tori `𝕋_m`, with values in a space `E` with a
real form, read in charts `c_m`, `c'_m` of the translations of `T^{(n+1)}`, be for all large `m`
decimated bond-local stencils in `z`, with coefficients `C` on the slots of one reference torus
`𝕋_{m'}` which are `C²` at `0`.  Then the vertices of `A` at the Bloch waves of `z` have the symbols
of this stencil: a shift is a translation of `T^{(n+1)}`, so the charts are their own fine charts,
and the slots are the bonds of the reference torus at their signed representatives, read at the
scale `L^{n+1-j}`.  The coefficients are those of `A_{m'}` (`referenceStencilCoeff`,
`contDiffAt_referenceStencilCoeff`), or of a family from which `A` is read. -/
theorem hasStencilBlochVertexSymbolsAlong_of_reference (hj : j ≤ n + 1)
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E'] (eE : RealForm E E')
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m j) → E) →
      PiLp 2 (fun _ : Y m ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' m ↦ W₀))
    {C : Site ((P.chainScales n m').cellNum (n + 1)) → D' → D →
      (Fin 4 × Site (P.levelSize n m' j) → E) → V₀ →L[ℝ] W₀}
    (hS : ∀ᶠ m in atTop, IsDecimatedBondLocalStencil (c m) (c' m) id (P.towerTranslationHom n m j)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2) C (A m))
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasStencilBlochVertexSymbolsAlong atTop c c' (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ e₀) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ e₀') 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦ eE)
      (fun m _ ↦ A m) eE e₀ e₀' id C
      (stencilReading 1 (fun _ _ ↦ 0) id (fun _ _ ↦ 0) ZMod.piValMinAbs)
      (stencilSlots (L ^ (n + 1 - j)) (fun b i ↦ blockOffset (L ^ (n + 1 - j)) (b.2 i))
        (fun b ↦ (b.1, ())) (fun _ _ ↦ 0) Prod.fst fun x ↦ ZMod.piValMinAbs x.2) :=
  hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1 - j))
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m j)
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun _ ↦ one_mul _)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ AddAction.FundamentalChart.isAffineIntOver_refl (c m))
    (fun m ↦ AddAction.FundamentalChart.isAffineIntOver_refl (c' m))
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (.of_forall fun _ z ↦ by simp) (.of_forall fun _ z ↦ P.towerTranslationHom_intCast hj z) hC
    (hS.mono fun _ hm _ ↦ hm) eE e₀ e₀'

end Symbols

end CoreLean.WilsonLoop.ZeroCouplingSetting
