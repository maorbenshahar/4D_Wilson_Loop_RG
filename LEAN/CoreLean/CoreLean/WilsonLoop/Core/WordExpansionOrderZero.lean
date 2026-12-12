import CoreLean.WilsonLoop.Core.FamilyWordExpansion
import CoreLean.WilsonLoop.Core.LocalisationField

/-!
# The expansion of the word in the localisation parameters at the step from order zero

[WL] `lem:word-expansion` asks two things of the factors of a word at the configurations
`e^{iη𝐇(s, B')}U_{k+1}` of the localisation expansion: their locality (the remark after
`eq:parameter-expansion`, from the property (b) of the parameters) and their analyticity ("The
domain of the factors", from the property (c)).  For the transports along the bonds of the loops
both follow from the same properties of the field `𝐇`, link by link: the transport along a bond
at `e^{iB¹}⋯e^{iBᵐ}U` reads the moves at the positive bond which carries it only
(`UnitaryRep.bondTransportC_congr`), so that the transport at moves which, at that positive bond,
depend only on the components touching a set `D` of cubes, depends only on those components
(`UnitaryRep.dependsOnTouching_bondTransportC`), and it is analytic where the moves are
(`UnitaryRep.analyticAt_bondTransportC_comp`).

At the step from order zero ([WL] `sec:localisation-expansion`, "The step from order zero") the
field is `𝐇(s, B')(b) = s(Δ_b)B'(b)`, `Δ_b` the cube of `π_0` which contains the initial site of
`b`, and `η = 1` (`LocalisationField.ofCube`).  It reads at each positive bond the parameter of one
cube (`LocalisationField.dependsOnTouching_ofCube`), which is a cube of every bond carried by it,
and it is linear in `s`.  The words of the step `0` consist of transports alone: the family is
empty, and its word is the product of the leading words `Π_c ntr π_c(U(γ_c))`, for the loops of
an ensemble the observable `W_𝒞` (`Ensemble.prod_ntrL_toHom_hol_eq_observable`).  So the
expansion holds at the step from order zero with nothing assumed: the product of the leading words
at the configuration of integration `e^{iB'}U_1` is `Σ_𝔜 w(∅, 𝔜)`
(`prod_ntrL_move_hol_eq_sum`; for the observable of an ensemble,
`Ensemble.observable_move_eq_sum`), the term of `𝔜 = ∅` being the product at `U_1`
(`IsArcFamily.expansionTerm_orderZeroTransport_empty`).

## Main definitions

* `CoreLean.WilsonLoop.orderZeroTransport`: the transports `π_c(e^{i𝐇(s, B')}U(b))` of the step
  from order zero.
* `CoreLean.WilsonLoop.Ensemble.noIntervals`: the intervals of the empty family on the loops of an
  ensemble.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.dependsOnTouching_bondTransportC`: the transports along a bond
  at local moves are local.  (With `UnitaryRep.analyticAt_bondTransportC_comp` of
  `Lattice/ComplexTransport.lean` they are local and analytic at local analytic moves.)
* `CoreLean.WilsonLoop.LocalisationField.dependsOnTouching_ofCube`: the field of the step from
  order zero is local.
* `CoreLean.WilsonLoop.dependsOnTouching_orderZeroTransport`,
  `CoreLean.WilsonLoop.analyticAt_orderZeroTransport`: the transports of the step from order zero
  are local and entire.
* `CoreLean.WilsonLoop.prod_ntrL_move_hol_eq_sum`: [WL] `lem:word-expansion` and
  `eq:word-expansion` at the step from order zero.
* `CoreLean.WilsonLoop.Ensemble.observable_move_eq_sum`: the same for the observable of an
  ensemble, at the canonical empty family `Ensemble.noIntervals`.
* `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_orderZeroTransport_empty`: its term of `𝔜 = ∅` is
  the product of the leading words at `U_1`, those of the step `1`;
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty`: the same for
  any graph of the components and any sets of the factors.

## Implementation notes

* The loops are any paths `γ_c` with continuous unitary representations `π_c`, irreducible or not
  (for an ensemble, the loops read on the fine lattice and their irreducible representations,
  `π_c.toUnitaryRep`).  The parameters are those of the cubes of any grid `g`
  of the fine lattice (in [WL] `π_0`), with the cube `g.cubeOf x` of the initial site `x` of each
  positive bond `(μ, x)`.  The field is the function `s ↦ (μ, x) ↦ s(g.cubeOf x)B'(μ, x)` of
  `LocalisationField.ofCube` (`ofCube_apply`), written out, since it needs no radii: it is entire
  in `s` and linear in `B'`.
* The insertions of the steps `k ≥ 1` (`def:dressed-loop`(iii)) and the field `𝐇` of those steps
  with its locality (b) are not formalised yet; the general form of the expansion is
  `IsArcFamily.word_one_eq_sum`.  The lemmas on `bondTransportC` reduce its hypotheses on the
  transports to the locality and analyticity of the field at each positive bond.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`: the properties
  (a)–(c) of the parameters, "The step from order zero", "The domain of the factors",
  `eq:parameter-expansion` and the remark after it, `lem:word-expansion`, `eq:word-expansion`.
-/

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transports along a bond at local moves -/

namespace UnitaryRep

variable {d : ℕ} (π : UnitaryRep G d) (hG : G.LieInput) {ι : Type*} [DecidableEq ι]
  (Γ : SimpleGraph ι)

/-- **The transport along a bond at local moves is local** ([WL] `sec:localisation-expansion`,
the remark after `eq:parameter-expansion`: a transport "has its value at `U_{k+1}` unless the
interior of a component meets" its bond): if each of the moves `Bʲ(s)`, at the positive bond which
carries `t`, depends only on the parameters of the components touching `D`, so does the transport
along `t` at `e^{iB¹(s)}⋯e^{iBᵐ(s)}V`. -/
theorem dependsOnTouching_bondTransportC (V : GField G n)
    {Bs : List ((ι → ℂ) → Fin 4 → Site n → Mat)} (t : Bond n) {D : Finset ι}
    (hBs : ∀ B ∈ Bs, ParamExp.DependsOnTouching Γ D fun s ↦ B s t.posCoord.1 t.posCoord.2) :
    ParamExp.DependsOnTouching Γ D fun s ↦ π.bondTransportC hG V (Bs.map (· s)) t :=
  fun S p hp ↦ π.bondTransportC_congr hG V t <| by
    simp only [List.map_map]
    exact List.map_congr_left fun B hB ↦ hBs B hB S p hp

end UnitaryRep

/-! ### The field of the step from order zero -/

namespace LocalisationField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The field of the step from order zero is local** ([WL] `sec:localisation-expansion`, "The
step from order zero": "(b) holds with `𝐇_Y(s, B')` the restriction of `𝐇(s, B')` to the bonds
with initial site in `Y`"): at the positive bond `(μ, x)` the field `s(Δ_{μ,x})B'(μ, x)` reads the
parameter of the cube `Δ_{μ,x}` only. -/
theorem dependsOnTouching_ofCube [NeZero n] (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ}
    (hR : 1 < R) (hε : 0 < ε) (Γ : SimpleGraph ι) (B' : Fin 4 → Site n → Mat) (μ : Fin 4)
    (x : Site n) :
    ParamExp.DependsOnTouching Γ {Δ μ x} fun s ↦ ofCube hG Δ hR hε s B' μ x :=
  .of_dependsOn fun s s' h ↦ by rw [ofCube_apply, ofCube_apply, h (Δ μ x) (by simp)]

end LocalisationField

/-- **The cube of the positive bond carrying a bond is a cube of the bond**: the initial site of
`t.posCoord` is an end of `t`. -/
theorem CubeGrid.cubeOf_posCoord_mem_bondCubes (g : CubeGrid n) (t : Bond n) :
    g.cubeOf t.posCoord.2 ∈ g.bondCubes t := by
  obtain ⟨x, μ, _ | _⟩ := t
  · simp [Bond.plus]
  · simp

/-! ### The expansion of the word at the step from order zero -/

section OrderZero

open CyclicArc

variable {m : ℕ} [NeZero m] (hG : G.LieInput) (g : CubeGrid m) (U : GField G m)
  (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) {κ : Type*} {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))

/-- **The transports of the step from order zero** ([WL] `sec:localisation-expansion`, "The step
from order zero"): on the loop `c`, with the representation `π_c`, the transport
`π_c(e^{i𝐇(s, B')}U(b))` along the fine bond `b`, at the field `𝐇(s, B')(μ, x) = s(Δ_x)B'(μ, x)`
of `LocalisationField.ofCube` with `Δ_x` the cube of the grid `g` which contains `x`. -/
noncomputable def orderZeroTransport (s : g.Idx → ℂ) (c : κ) (b : Bond m) :
    Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (π c).bondTransportC hG U [fun μ x ↦ s (g.cubeOf x) • B' μ x] b

/-- **The transports of the step from order zero are local**: along each bond they read the
parameters of the components touching the cubes of the bond. -/
theorem dependsOnTouching_orderZeroTransport (c : κ) (b : Bond m) :
    ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.bondCubes b)
      fun s ↦ orderZeroTransport hG g U B' π s c b :=
  (π c).dependsOnTouching_bondTransportC hG _ U
    (Bs := [fun s μ x ↦ s (g.cubeOf x) • B' μ x]) b <| by
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact (LocalisationField.dependsOnTouching_ofCube hG (fun _ x ↦ g.cubeOf x)
      one_lt_two one_pos _ B' b.posCoord.1 b.posCoord.2).mono
      (singleton_subset_iff.2 (g.cubeOf_posCoord_mem_bondCubes b))

/-- **The transports of the step from order zero are entire** in the parameters. -/
theorem analyticAt_orderZeroTransport (c : κ) (b : Bond m) (s : g.Idx → ℂ) :
    AnalyticAt ℂ (fun s ↦ orderZeroTransport hG g U B' π s c b) s := by
  have hH : AnalyticAt ℂ (fun (s : g.Idx → ℂ) (μ : Fin 4) (x : Site m) ↦
      s (g.cubeOf x) • B' μ x) s := by
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    have hs : AnalyticAt ℂ (fun s : g.Idx → ℂ ↦ s (g.cubeOf x)) s :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : g.Idx ↦ ℂ) (g.cubeOf x)).analyticAt s
    exact hs.smul analyticAt_const
  have key := (π c).analyticAt_bondTransportC_comp hG U b
    (Bs := [fun s μ x ↦ s (g.cubeOf x) • B' μ x]) (z := s) (by simpa using hH)
  simp only [List.map_cons, List.map_nil] at key
  exact key

/-- At the parameters `1` the field of the step from order zero is `B'`, and the transports of the
step are those of the configuration of integration `e^{iB'}U` ([WL] property (a)). -/
theorem orderZeroTransport_one (hB' : ∀ μ x, B' μ x ∈ G.lie) (c : κ) (b : Bond m) :
    orderZeroTransport hG g U B' π 1 c b =
      (π c ((U.move B' hB').val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have := (π c).transportC_singleton hG U hB' [b]
  simp only [UnitaryRep.transportC_cons, UnitaryRep.transportC_nil, mul_one,
    GField.hol_eq_prod] at this
  simpa [orderZeroTransport] using this

/-- At the parameters `0` the field of the step from order zero vanishes, and the transports of
the step are those of `U` ([WL] property (a)). -/
theorem orderZeroTransport_zero (c : κ) (b : Bond m) :
    orderZeroTransport hG g U B' π 0 c b = (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  have := (π c).transportC_nil_left hG U [b]
  simp only [UnitaryRep.transportC_cons, UnitaryRep.transportC_nil, mul_one,
    GField.hol_eq_prod] at this
  have h0 : (fun μ x ↦ (0 : g.Idx → ℂ) (g.cubeOf x) • B' μ x) = 0 := by
    funext μ x
    simp
  rw [orderZeroTransport, h0, UnitaryRep.bondTransportC_zero_cons]
  simpa using this

variable [Fintype κ] [DecidableEq κ] {γ : κ → List (Bond m)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}

/-- **[WL] `lem:word-expansion` at the step from order zero** ([WL] `sec:localisation-expansion`,
"The step from order zero", `eq:parameter-expansion` and `eq:word-expansion`): the words of the
step `0` consist of transports alone, and the family is empty.  For loops `γ_c` with
representations `π_c` and a field `B'` with values in `𝔤`, the product
`Π_c ntr π_c((e^{iB'}U)(γ_c))` of the leading words at the configuration of integration
`e^{iB'}U` (for the loops of an ensemble, the observable,
`Ensemble.prod_ntrL_toHom_hol_eq_observable`) is `Σ_𝔜 w(∅, 𝔜)`, the sum over the finite sets `𝔜`
of connected unions of cubes of the grid `g` which meet a cube of a bond of a loop and are
pairwise separated, the empty set included; the term `w(∅, 𝔜)` is formed from the tensors `Y_G`
of the groups of transports `π_c(e^{i𝐇(s, B')}U(b))` at the field of the step from order zero,
`𝐇(s, B')(μ, x) = s(Δ_x)B'(μ, x)`.  Nothing is assumed: the locality and the analyticity of the
transports are proved (`dependsOnTouching_orderZeroTransport`, `analyticAt_orderZeroTransport`).
The family is any empty family `∅ : Finset Q` of groups with intervals `ints`, with any
insertions `Y` and dependence sets `dep` (there are none). -/
theorem prod_ntrL_move_hol_eq_sum [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (hB' : ∀ μ x, B' μ x ∈ G.lie) (h : IsArcFamily ints (∅ : Finset Q)) (dep : Q → Finset (Site m))
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ∏ c, ntrL (π c ((U.move B' hB').hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ g.bondCubes dep,
        h.expansionTerm g g.bondCubes dep (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
          (fun _ ↦ ntrL) (orderZeroTransport hG g U B' π) Y 𝔜 := by
  rw [← h.word_one_eq_sum g g.bondCubes dep (fun _ ↦ ntrL)
      (fun c _ ↦ dependsOnTouching_orderZeroTransport hG g U B' π c _)
      (fun W ↦ (notMem_empty _ W.2).elim) one_lt_two
      (fun c _ s _ ↦ analyticAt_orderZeroTransport hG g U B' π c _ s)
      (fun W ↦ (notMem_empty _ W.2).elim), h.word_empty]
  simp only [UnitaryRep.coe_apply_hol]
  refine prod_congr rfl fun c _ ↦ congrArg (fun l ↦ ntrL (List.prod l)) ?_
  exact List.map_congr_left fun b _ ↦ (orderZeroTransport_one hG g U B' π hB' c b).symm

/-- **The term of `𝔜 = ∅` at the step from order zero is the product of the leading words at
`U`** ([WL] `lem:word-expansion`: "the term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`; for `𝔅 = ∅`
it is the product of the leading words of the step `k + 1`"): over no component every transport
has its value at `s = 0`, the transport of `U`, and the term is `Π_c ntr π_c(U(γ_c))`, for any
graph `Γ` of the components and any sets `D a` of the factors.  At the graph of the walls and the
cubes of the factors this is `IsArcFamily.expansionTerm_orderZeroTransport_empty`. -/
theorem IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty
    (h : IsArcFamily ints (∅ : Finset Q)) (Γ : SimpleGraph g.Idx)
    (D : familyFactors ints ∅ → Finset g.Idx)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord
        (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) (fun _ ↦ ntrL) 1
        (familyFactorPlaces ints ∅) (familyFactors ints ∅))) D
      (fun a s ↦ h.factorTensor (orderZeroTransport hG g U B' π s) (Y s) a) ∅ =
      ∏ c, ntrL (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) := by
  rw [h.paramExp_expansionTerm_empty_eq_prod g Γ D]
  simp only [UnitaryRep.coe_apply_hol]
  refine prod_congr rfl fun c _ ↦ congrArg (fun l ↦ ntrL (List.prod l)) ?_
  exact List.map_congr_left fun b _ ↦ orderZeroTransport_zero hG g U B' π c b

/-- **The term `w(∅, ∅)` at the step from order zero is the product of the leading words at `U`**
([WL] `lem:word-expansion`: "for `𝔅 = ∅` it is the product of the leading words of the step
`k + 1`"): `Π_c ntr π_c(U(γ_c))`, those of the step `1`. -/
theorem IsArcFamily.expansionTerm_orderZeroTransport_empty (h : IsArcFamily ints (∅ : Finset Q))
    (dep : Q → Finset (Site m))
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.expansionTerm g g.bondCubes dep (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
        (fun _ ↦ ntrL) (orderZeroTransport hG g U B' π) Y ∅ =
      ∏ c, ntrL (π c (U.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) :=
  IsArcFamily.paramExp_expansionTerm_orderZeroTransport_empty hG g U B' π h _ _ Y

end OrderZero

/-! ### The observable of an ensemble -/

namespace Ensemble

variable {r : ℕ} [NeZero (r * n)] (hG : G.LieInput) (E : Ensemble n G) (g : CubeGrid (r * n))
  (U : GField G (r * n)) (B' : Fin 4 → Site (r * n) → Matrix (Fin N) (Fin N) ℂ)

/-- **No intervals on the loops of an ensemble**: the intervals of the members of a family without
members, the canonical empty family of the steps from order zero. -/
abbrev noIntervals : Empty → Finset (Σ c : Fin E.loops.length,
    CyclicArc (refinePath r E.loops[c].1.bonds).length) :=
  fun _ ↦ ∅

/-- **[WL] `lem:word-expansion` at the step from order zero, for the observable of an ensemble**
([WL] `sec:localisation-expansion`, "The step from order zero", and `eq:ensemble-observable`): the
observable `W_𝒞 = Π_i χ_i` at the configuration of integration `e^{iB'}U`, for a field `B'` with
values in `𝔤`, is `Σ_𝔜 w(∅, 𝔜)`, the sum over the families `𝔜` of connected, pairwise separated
unions of cubes of the grid `g` which meet a cube of a fine bond of a loop, of the terms of the
empty family at the transports `π_c(e^{i𝐇(s, B')}U(b))` of the field `𝐇(s, B')(μ, x) =
s(Δ_x)B'(μ, x)` of the step (`prod_ntrL_move_hol_eq_sum` at the canonical empty family
`Ensemble.noIntervals`).  Its term of `𝔜 = ∅` is the observable at `U`
(`IsArcFamily.expansionTerm_orderZeroTransport_empty`,
`Ensemble.prod_ntrL_toHom_hol_eq_observable`). -/
theorem observable_move_eq_sum [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (hB' : ∀ μ x, B' μ x ∈ G.lie) :
    E.observable r (U.move B' hB') =
      ∑ 𝔜 ∈ g.activeFamilies E.noIntervals ∅ g.bondCubes (fun _ ↦ ∅),
        (isArcFamily_empty (ints := E.noIntervals)).expansionTerm g g.bondCubes (fun _ ↦ ∅)
          (𝒜 := fun c ↦ Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) (fun _ ↦ ntrL)
          (orderZeroTransport hG g U B' fun c : Fin E.loops.length ↦ E.loops[c].2.toUnitaryRep)
          (fun _ W ↦ isEmptyElim W) 𝔜 := by
  rw [← E.prod_ntrL_toHom_hol_eq_observable]
  exact prod_ntrL_move_hol_eq_sum hG g U B' (fun c : Fin E.loops.length ↦ E.loops[c].2.toUnitaryRep)
    hB'
    isArcFamily_empty _ _

end Ensemble

end CoreLean.WilsonLoop
