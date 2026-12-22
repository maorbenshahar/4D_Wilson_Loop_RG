import CoreLean.WilsonLoop.Core.BlockLineAverage
import CoreLean.WilsonLoop.Core.BondLocalMap

/-!
# Composites of decimated bond-local maps

Supplement `S-sec:symbols` ("Symbols": the maps are local, with coefficients which are functions of
the configuration near the site), `S-lem:top-taylor` (i).  A decimated bond-local map
(`IsDecimatedBondLocalMap`) from the fields of the bonds of `(ℤ/n)^4` to those of `(ℤ/n')^4`, read
on the chart of the bonds `(FundamentalChart.self _).prodSnd (Fin 4)`, reads at the bond `(μ, y)`
the field at the slots `(κ_j, ι(y) + w_j)` through a coefficient `C_μ`.  When the decimation `ι`
scales the integer offsets by `L` (`IsScaling`), a decimated bond-local map `G` after it gives a
decimated bond-local map: `G(F(b))` reads `b` at the slots
`(κ_j, ι(ι'(y) + w'_i) + w_j) = (κ_j, ι(ι'(y)) + L w'_i + w_j)`, through the coefficients
`C'_{d''}(C_{κ'_i}(Z_{i, ·}))_i` (`IsDecimatedBondLocalMap.comp`).  The coefficients are of class
`C^k` at `Z₀` when those of `F` are at the rows of `Z₀` and those of `G` at their values
(`contDiffAt_bondLocalCompCoeff`); in particular at `0` when those of `F` vanish at `0`
(`contDiffAt_bondLocalCompCoeff_zero`).

This is how the relative average of the chain at `1`, the composite of the relative averages of
one step, is seen to be bond-local, the form in which the bilinear symbols of its second derivative
are read off (`hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main definitions

* `bondLocalCompCoeff C' C κ'`: the coefficients of the composite.
* `BondLocalStencil`: the slots and the coefficients of a decimated bond-local map, one for all
  the tori; `BondLocalStencil.IsStencilOf σ k F`: the map `F` has the stencil `σ` after a map
  scaling the offsets by `k` and fixing the origin; `BondLocalStencil.IsRegular σ k`: its
  coefficients are of class `C^k` at `0` and vanish there.
* `BondLocalStencil.id`, `BondLocalStencil.comp`: the stencils of the identity and of composites.

## Main statements

* `IsDecimatedBondLocalMap.comp`: the composite of two decimated bond-local maps.
* `IsDecimatedBondLocalMap.map`, `IsDecimatedBondLocalMap.precomp`,
  `IsDecimatedBondLocalMap.const_smul`, `IsDecimatedBondLocalMap.add`: the pointwise maps of the
  values and of the fields, and sums.
* `contDiffAt_bondLocalCompCoeff`, `contDiffAt_bondLocalCompCoeff_zero`, `bondLocalCompCoeff_zero`:
  the coefficients of the composite are of class `C^k`, and at `0`.
* `BondLocalStencil.IsStencilOf.comp`, `BondLocalStencil.IsRegular.comp`: composites of maps with
  stencils.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

open AddAction Function

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

/-! ### Composites -/

attribute [local instance] AddAction.prodSnd

section Coeff

variable {D'' J J' E E' W₀ : Type*} [Fintype J] [Fintype J'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W₀]
  [NormedSpace ℝ W₀]

/-- **The coefficients of a composite of bond-local maps**: the values `Z_{(i, j)}` at the slots
`(i, j)` of the composite give `C'_{d''}(C_{κ'_i}(Z_{(i, ·)}))_i`. -/
def bondLocalCompCoeff (C' : D'' → (J' → E') → W₀) (C : Fin 4 × Unit → (J → E) → E')
    (κ' : J' → Fin 4) (d'' : D'') (Z : J' × J → E) : W₀ :=
  C' d'' fun i ↦ C (κ' i, ()) fun j ↦ Z (i, j)

/-- **The coefficients of a composite are of class `C^k`** at `Z₀` when those of the first map are
at the rows `Z₀(i, ·)` and those of the second at their values `(C_{κ'_i}(Z₀(i, ·)))_i`. -/
theorem contDiffAt_bondLocalCompCoeff {k : WithTop ℕ∞} {C' : D'' → (J' → E') → W₀}
    {C : Fin 4 × Unit → (J → E) → E'} {κ' : J' → Fin 4} {d'' : D''} {Z₀ : J' × J → E}
    (hC' : ContDiffAt ℝ k (C' d'') fun i ↦ C (κ' i, ()) fun j ↦ Z₀ (i, j))
    (hC : ∀ i, ContDiffAt ℝ k (C (κ' i, ())) fun j ↦ Z₀ (i, j)) :
    ContDiffAt ℝ k (bondLocalCompCoeff C' C κ' d'') Z₀ := by
  have hrow (i : J') : ContDiffAt ℝ k (fun Z : J' × J → E ↦ C (κ' i, ()) fun j ↦ Z (i, j)) Z₀ := by
    have hl : ContDiff ℝ k fun Z : J' × J → E ↦ fun j ↦ Z (i, j) :=
      contDiff_pi.2 fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J' × J ↦ E)
        (i, j)).contDiff
    exact (hC i).comp Z₀ hl.contDiffAt
  exact hC'.comp Z₀ (contDiffAt_pi.2 hrow)

/-- **The coefficients of a composite are of class `C^k` at `0`** when those of the two maps are,
and the coefficients of the first one vanish at `0`. -/
theorem contDiffAt_bondLocalCompCoeff_zero {k : WithTop ℕ∞} {C' : D'' → (J' → E') → W₀}
    {C : Fin 4 × Unit → (J → E) → E'} {κ' : J' → Fin 4} {d'' : D''}
    (hC' : ContDiffAt ℝ k (C' d'') 0) (hC : ∀ i, ContDiffAt ℝ k (C (κ' i, ())) 0)
    (hC₀ : ∀ i, C (κ' i, ()) 0 = 0) :
    ContDiffAt ℝ k (bondLocalCompCoeff C' C κ' d'') 0 :=
  contDiffAt_bondLocalCompCoeff (by rwa [show (fun i ↦ C (κ' i, ()) fun j ↦
    (0 : J' × J → E) (i, j)) = 0 from funext hC₀]) hC

end Coeff

section CoeffZero

variable {D'' J J' E E' W₀ : Type*} [Zero E] [Zero E']

/-- **The coefficients of a composite at `0`** are those of the second map at `0` when those of the
first map vanish at `0`. -/
theorem bondLocalCompCoeff_zero {C' : D'' → (J' → E') → W₀} {C : Fin 4 × Unit → (J → E) → E'}
    {κ' : J' → Fin 4} (hC₀ : ∀ i, C (κ' i, ()) 0 = 0) (d'' : D'') :
    bondLocalCompCoeff C' C κ' d'' 0 = C' d'' 0 := by
  have h₀ : (fun i ↦ C (κ' i, ()) fun j ↦ (0 : J' × J → E) (i, j)) = 0 := funext hC₀
  rw [bondLocalCompCoeff, h₀]

end CoeffZero

section Comp

variable {n n' n'' : ℕ} {E E' W₀ W₁ D' D'' J J' : Type*} {Y' Y'' : Type*} [AddAction (Site n') Y']
  [AddAction (Site n'') Y''] {c' : FundamentalChart (Site n') D' Y'}
  {c'' : FundamentalChart (Site n'') D'' Y''} {L : ℤ} {ι : Site n' → Site n}
  {ι' : Site n'' → Site n'} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}

/-- **The composite of decimated bond-local maps is decimated bond-local** (Supplement
`S-sec:symbols`, "Symbols"): if `F` reads the field `b` at the bond `(μ, y)` at the slots
`(κ_j, ι(y) + w_j)` through `C_μ`, `ι` scales the integer offsets by `L` (`IsScaling`), and `G`
reads `F(b)` at the slots `(κ'_i, ι'(y'') + w'_i)` through `C'_{d''}`, then `G(F(b))` reads `b`
at the slots `(κ_j, ι(ι'(y'')) + L w'_i + w_j)` through `bondLocalCompCoeff C' C κ'`. -/
theorem IsDecimatedBondLocalMap.comp {C : Fin 4 × Unit → (J → E) → E'}
    {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Fin 4 × Site n' ↦ E')} {κ' : J' → Fin 4}
    {w' : J' → Fin 4 → ℤ} {C' : D'' → (J' → E') → W₀}
    {G : (Fin 4 × Site n' → E') → PiLp 2 (fun _ : Y'' ↦ W₀)} (hι : IsScaling L ι)
    (hF : IsDecimatedBondLocalMap ((FundamentalChart.self (Site n')).prodSnd (Fin 4)) ι κ w C F)
    (hG : IsDecimatedBondLocalMap c'' ι' κ' w' C' G) :
    IsDecimatedBondLocalMap c'' (ι ∘ ι') (fun p : J' × J ↦ κ p.2)
      (fun p μ ↦ L * w' p.1 μ + w p.2 μ) (bondLocalCompCoeff C' C κ') fun b ↦ G (F b).ofLp := by
  intro b y d''
  rw [hG, bondLocalCompCoeff]
  congr 1
  funext i
  have h := hF b (ι' y + fun μ ↦ (w' i μ : ZMod n')) (κ' i, ())
  rw [FundamentalChart.prodSnd_equiv_apply, FundamentalChart.self_equiv_apply] at h
  rw [h, ← ofs, hι]
  congr 1
  funext j
  congr 2
  funext μ
  simp only [ofs, comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The identity of the fields of the bonds is a bond-local map**, with one slot per direction:
at the bond `(μ, y)` it reads the slot `(μ, y)`. -/
theorem isDecimatedBondLocalMap_id :
    IsDecimatedBondLocalMap ((FundamentalChart.self (Site n)).prodSnd (Fin 4)) id id 0
      (fun d Z ↦ Z d.1) fun b : Fin 4 × Site n → E ↦ WithLp.toLp 2 b := fun b y d ↦ by
  simp [Pi.add_def]

variable {C : D' → (J → E) → W₀} {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)}

/-- **A pointwise map of the values of a decimated bond-local map** gives a decimated bond-local
map, with the coefficients `φ ∘ C_{d'}`. -/
theorem IsDecimatedBondLocalMap.map (hF : IsDecimatedBondLocalMap c' ι κ w C F) (φ : W₀ → W₁) :
    IsDecimatedBondLocalMap c' ι κ w (fun d' Z ↦ φ (C d' Z))
      fun b ↦ WithLp.toLp 2 fun y ↦ φ ((F b).ofLp y) := fun b y d' ↦ by
  simp only [hF b y d']

/-- **A decimated bond-local map times a constant** is decimated bond-local. -/
theorem IsDecimatedBondLocalMap.const_smul {R : Type*} [SMul R W₀]
    (hF : IsDecimatedBondLocalMap c' ι κ w C F) (r : R) :
    IsDecimatedBondLocalMap c' ι κ w (fun d' Z ↦ r • C d' Z) fun b ↦ r • F b := fun b y d' ↦ by
  rw [WithLp.ofLp_smul, Pi.smul_apply, hF b y d']

/-- **The sum of two decimated bond-local maps with the same slots** is decimated bond-local, with
the sums of the coefficients. -/
theorem IsDecimatedBondLocalMap.add [AddCommGroup W₀] {C' : D' → (J → E) → W₀}
    {G : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)}
    (hF : IsDecimatedBondLocalMap c' ι κ w C F) (hG : IsDecimatedBondLocalMap c' ι κ w C' G) :
    IsDecimatedBondLocalMap c' ι κ w (fun d' Z ↦ C d' Z + C' d' Z) fun b ↦ F b + G b :=
  fun b y d' ↦ by rw [WithLp.ofLp_add, Pi.add_apply, hF b y d', hG b y d']

/-- **A decimated bond-local map after a pointwise map of the fields** is decimated bond-local,
with the coefficients `C_{d'}(ψ ∘ ·)`. -/
theorem IsDecimatedBondLocalMap.precomp {E₀ : Type*} (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (ψ : E₀ → E) :
    IsDecimatedBondLocalMap c' ι κ w (fun d' Z ↦ C d' (ψ ∘ Z)) fun b ↦ F (ψ ∘ b) :=
  fun b y d' ↦ hF (ψ ∘ b) y d'

end Comp

/-! ### Stencils -/

/-- **The stencil of a decimated bond-local map** (Supplement `S-sec:symbols`, "Symbols"; Core
`prop:relative-average`(viii), "One function for all scales"): finitely many slots `j ∈ J`, each a
direction `κ_j` and an integer offset `w_j`, and the coefficients `C_d`, functions of the values
at the slots.  A map has the stencil when it reads, at the bond `(μ, y)`, the field at the slots
`(κ_j, ι(y) + w_j)` through `C_{(μ, ())}` (`BondLocalStencil.IsStencilOf`); one stencil serves the
maps of all the tori of a sequence. -/
structure BondLocalStencil (D E W : Type*) where
  /-- The slots. -/
  J : Type
  [fintype : Fintype J]
  /-- The direction of each slot. -/
  κ : J → Fin 4
  /-- The integer offset of each slot. -/
  w : J → Fin 4 → ℤ
  /-- The coefficients, functions of the values at the slots. -/
  C : D → (J → E) → W

attribute [instance] BondLocalStencil.fintype

namespace BondLocalStencil

section Basic

variable {D D'' E E' W : Type*}

/-- **A stencil of a map decimated by `k`**: `F` reads the field `b` of the bonds of `(ℤ/n)^4` at
the bond `(μ, y)` of `(ℤ/n')^4` at the slots `(κ_j, ι(y) + w_j)` through `C_{(μ, ())}`, for a map
`ι` which scales the integer offsets by `k` (`IsScaling`) and fixes the origin. -/
def IsStencilOf (σ : BondLocalStencil (Fin 4 × Unit) E W) (k : ℤ) {n n' : ℕ}
    (F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Fin 4 × Site n' ↦ W)) : Prop :=
  ∃ ι : Site n' → Site n, IsScaling k ι ∧ ι 0 = 0 ∧
    IsDecimatedBondLocalMap ((FundamentalChart.self (Site n')).prodSnd (Fin 4)) ι σ.κ σ.w σ.C F

/-- **The stencil of the identity**: one slot per direction, at offset `0`. -/
protected def id (E : Type*) : BondLocalStencil (Fin 4 × Unit) E E where
  J := Fin 4
  κ := _root_.id
  w := 0
  C d Z := Z d.1

theorem isStencilOf_id {n : ℕ} :
    (BondLocalStencil.id E).IsStencilOf 1 fun b : Fin 4 × Site n → E ↦ WithLp.toLp 2 b :=
  ⟨_root_.id, fun z w ↦ by simp, rfl, isDecimatedBondLocalMap_id⟩

/-- **The stencil of a composite** (`IsDecimatedBondLocalMap.comp`): the slots `(i, j)`, read at
`(κ_j, L w'_i + w_j)`, with the coefficients `C'_{d''}(C_{κ'_i}(Z_{i, ·}))_i`
(`bondLocalCompCoeff`). -/
def comp (σ' : BondLocalStencil D'' E' W) (σ : BondLocalStencil (Fin 4 × Unit) E E') (L : ℤ) :
    BondLocalStencil D'' E W where
  J := σ'.J × σ.J
  κ p := σ.κ p.2
  w p μ := L * σ'.w p.1 μ + σ.w p.2 μ
  C := bondLocalCompCoeff σ'.C σ.C σ'.κ

/-- **The composite of maps with stencils** has the composite stencil, decimated by the product of
the scales. -/
theorem IsStencilOf.comp {σ' : BondLocalStencil (Fin 4 × Unit) E' W}
    {σ : BondLocalStencil (Fin 4 × Unit) E E'} {L L' : ℤ} {n n' n'' : ℕ}
    {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Fin 4 × Site n' ↦ E')}
    {G : (Fin 4 × Site n' → E') → PiLp 2 (fun _ : Fin 4 × Site n'' ↦ W)}
    (hF : σ.IsStencilOf L F) (hG : σ'.IsStencilOf L' G) :
    (σ'.comp σ L).IsStencilOf (L * L') fun b ↦ G (F b).ofLp := by
  obtain ⟨ι, hι, hι₀, hF⟩ := hF
  obtain ⟨ι', hι', hι'₀, hG⟩ := hG
  exact ⟨ι ∘ ι', hι.comp hι', by simp [hι'₀, hι₀], hF.comp hι hG⟩

end Basic

section Regular

variable {D D'' E E' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A regular stencil**: its coefficients are of class `C^k` at `0` and vanish there. -/
structure IsRegular (σ : BondLocalStencil D E W) (k : WithTop ℕ∞) : Prop where
  contDiffAt (d : D) : ContDiffAt ℝ k (σ.C d) 0
  map_zero (d : D) : σ.C d 0 = 0

theorem isRegular_id {k : WithTop ℕ∞} : (BondLocalStencil.id E).IsRegular k where
  contDiffAt d :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ E) d.1).contDiff.contDiffAt
  map_zero _ := rfl

theorem IsRegular.comp {σ' : BondLocalStencil D'' E' W} {σ : BondLocalStencil (Fin 4 × Unit) E E'}
    {k : WithTop ℕ∞} (hσ' : σ'.IsRegular k) (hσ : σ.IsRegular k) (L : ℤ) :
    (σ'.comp σ L).IsRegular k where
  contDiffAt d := contDiffAt_bondLocalCompCoeff_zero (hσ'.contDiffAt d)
    (fun _ ↦ hσ.contDiffAt _) fun _ ↦ hσ.map_zero _
  map_zero d := (bondLocalCompCoeff_zero (fun _ ↦ hσ.map_zero _) d).trans (hσ'.map_zero d)

end Regular

end BondLocalStencil

end CoreLean.WilsonLoop
