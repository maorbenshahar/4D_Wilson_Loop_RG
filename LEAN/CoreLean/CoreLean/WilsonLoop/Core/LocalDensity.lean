module

public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.InitialDensity

/-!
# Densities indexed by histories, local densities, and the count of the boundary terms

Two properties of a density of the order `n` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) which the steps and the operations assume separately
from `def:density`:

* **The count of the boundary terms** (the remark after `def:density`, `eq:countable`): for every
  term, every `i ≤ n` and every cube `Δ` of `π_i`, `∑_{(j, X)} e^{-(κ_c + 1) d_j(X)} ≤ 2 c_dom`, the
  sum over the scales `j ≤ i` and the domains `X ∈ 𝐃_j` with `ī(X) = i` and `Δ ⊆ X^{(i)}` whose
  boundary term, or relic term, does not vanish identically.  `thm:step-density` assumes it.
* **Densities indexed by histories, local densities** (`def:local-density`): every term carries an
  index `𝔥_t ∈ 𝒜^{𝒬_n}`, a mark at every pair `(i, □)` of a scale `1 ≤ i ≤ n` and a cube `□` of
  `𝗌_i`; the density is local with the width `w` (the Core's `c`) if two terms whose indices agree
  on `K^{∼w}` agree near `K` (the condition (L)), and indices can be glued along trivial annuli
  (the condition (G₀)).  The exponentiation of the operation of `sec:r-operation` assumes it.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.HistorySlot`: the set `𝒬_n`; `HistorySlot.sites`,
  `HistorySlot.nbhd` (`□` and `□^{∼w}`); `CubeSystem.AgreeOn`: two indices agree on a set.
* `CoreLean.WilsonLoop.Density.HistoryIndexing`: the indices of the terms of a density.
* `CoreLean.WilsonLoop.TermAction.tildeConst`: the number `Ẽ_t` of `def:local-density`.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.Glues`: the condition (G₀).
* `CoreLean.WilsonLoop.Density.HistoryIndexing.LabelsLocal`: the clause of the condition (L) on the
  sets of the labels.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.SatisfiesL`: the condition (L), partial (see
  below); `Density.HistoryIndexing.IsLocal`: (L) and (G₀), "local with the width `w`".
* `CoreLean.WilsonLoop.CoreTerm.boundaryCount`, `CoreTerm.HasCountableBoundaryTerms`,
  `Density.HasCountableBoundaryTerms`: `eq:countable`.

## Main results

* `CoreLean.WilsonLoop.Density.HistoryIndexing.label_eq_of_index_eq`: the label of a term is a
  function of its index; `Density.HistoryIndexing.agreeNear_self`.
* `CoreLean.WilsonLoop.Label.AgreeIn.mem_largeCubes_iff`: labels which agree in a set have the same
  cubes of their regions of large fields in it.
* `CoreLean.WilsonLoop.Density.hasCountableBoundaryTerms_initial`,
  `Density.glues_initialIndexing`: the density `ϱ₀` has countable boundary terms, and its
  indexing by the empty history satisfies (G₀).

## Implementation notes

* **The condition (L) is partial** (ledger #112, with a gate: until it is complete, a theorem takes
  `SatisfiesL` or `IsLocal` as a hypothesis only to read off it one of the clauses which are stated
  in full: `SatisfiesL.labelsLocal`, `SatisfiesL.nonempty_sameOn`,
  `SatisfiesL.mem_rDomains_and_sameTermAt`, or the supports in the partial ones:
  `SatisfiesL.mem_boundaryDomains_and_support_eq`, `SatisfiesL.exists_relicTerm_support_eq`).
  Stated: the sets `Ω_j`, `Λ_j`, `S_j` agree in
  `K^{∼(w-1)}`; the components of `Z_n` in `K` are components of both terms with the same measures
  on the same fields (`DensityTerm.ComponentForm.SameOn`); the `𝐑`-terms with support in `K` are
  terms of the other, with the same function; the boundary and relic terms with support in `K` are
  terms of the other, **compared by their supports only**; and `Ẽ_t − Ẽ_{t'}` is a sum of local
  numbers.  Not stated: that the boundary and relic terms with support in `K` have the same
  *functions* (they depend on the pending variables of the relic regions, which are a type of each
  term here, not fields located in their regions), and the clause on the collected boundary terms
  (`def:collection`(ii), not yet defined; ledger #113).
* The marks form a type with a trivial mark; the Core's marks are a finite set, which the
  definitions here do not use.  That the label of a term is a function of its index
  (`def:local-density`) follows from the injectivity of the indexing.
* `□^{∼w}`, for a cube `□` of `𝗌_i`, is formed with the grid `𝗆_i`, and `K^{∼w}` with the grid
  `𝗋_n` (Core, `def:parameters`(ii)).
* In `eq:countable` a relic term of the scale `j` is the boundary term of the domain `{□}` of its
  marked cube (Core, the end of `def:other-terms`(iii)); the sum runs over the pairs `(j, X)`, so a
  domain which carries a boundary term and a relic term is counted once.
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The slots of a history -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **The set `𝒬_n`** (Core, `def:local-density`): the pairs `(i, □)` of an index `1 ≤ i ≤ n` and a
cube `□` of `𝗌_i`, written `(i - 1, □)` with `i - 1 : Fin n`. -/
abbrev HistorySlot (n : ℕ) (hn : n ≤ C.k) : Type :=
  Σ i : Fin n, (C.s ((i : ℕ) + 1) (by have := i.isLt; omega)).Idx

variable {C} {n : ℕ} {hn : n ≤ C.k}

/-- The scale `i` of a slot `(i, □)` is at most `k`. -/
theorem HistorySlot.succ_le (q : C.HistorySlot n hn) : (q.1 : ℕ) + 1 ≤ C.k := by
  have := q.1.isLt
  omega

/-- The cube `□` of a slot `(i, □)` as a set of sites. -/
def HistorySlot.sites (q : C.HistorySlot n hn) : Finset (Site C.size) :=
  (C.s ((q.1 : ℕ) + 1) q.succ_le).sites q.2

/-- The set `□^{∼w}` of a slot `(i, □)`: the cube `□` of `𝗌_i` and `w` layers of cubes of `𝗆_i`
about it (Core, `def:parameters`(ii)). -/
def HistorySlot.nbhd (q : C.HistorySlot n hn) (w : ℕ) : Finset (Site C.size) :=
  (C.m ((q.1 : ℕ) + 1) q.succ_le).unionSites
    (Cubes.enlargeIter w (CubeGrid.refine (C.m ((q.1 : ℕ) + 1) q.succ_le)
      (C.s ((q.1 : ℕ) + 1) q.succ_le) {q.2}))

/-- **The set `□^{∼1}` contains the sites within the side `L^i` of a cell of `T^{(i)}` of `□`**, for
a slot `(i, □)`. -/
theorem HistorySlot.mem_nbhd_one_of_dinf_le {q : C.HistorySlot n hn} {x y : Site C.size}
    (hx : x ∈ q.sites) (h : Blocks.dinf y x ≤ C.L ^ ((q.1 : ℕ) + 1)) : y ∈ q.nbhd 1 := by
  have hside : C.L ^ ((q.1 : ℕ) + 1) ≤ (C.m ((q.1 : ℕ) + 1) q.succ_le).side :=
    Nat.pow_le_pow_right C.L_pos (by omega)
  refine CubeGrid.mem_unionSites.2 (Cubes.mem_enlargeIter.2
    ⟨(C.m ((q.1 : ℕ) + 1) q.succ_le).cubeOf x, ?_, ?_⟩)
  · rw [CubeGrid.mem_refine, mem_singleton, CubeGrid.parent_cubeOf (C.m_side_dvd_s q.succ_le)]
    exact CubeGrid.mem_sites.1 hx
  · exact Cubes.Near.symm (CubeGrid.near_of_dinf_le (r := 1)
      (h.trans (hside.trans (one_mul _).ge)))

/-- The slot of the order `n + 1` of a slot of the order `n`. -/
def HistorySlot.castSucc {hk : n + 1 ≤ C.k} (q : C.HistorySlot n (Nat.le_of_succ_le hk)) :
    C.HistorySlot (n + 1) hk :=
  ⟨q.1.castSucc, q.2⟩

/-- The slot of the order `n + 1` of a cube of `𝗌_{n+1}`. -/
def HistorySlot.last (hk : n + 1 ≤ C.k) (b : (C.s (n + 1) hk).Idx) : C.HistorySlot (n + 1) hk :=
  ⟨Fin.last n, b⟩

/-- A property of the slots of the order `n + 1` holds if it holds at the slots of the order `n` and
at the cubes of `𝗌_{n+1}`. -/
theorem HistorySlot.forall_succ_iff {hk : n + 1 ≤ C.k} {p : C.HistorySlot (n + 1) hk → Prop} :
    (∀ q, p q) ↔ (∀ q : C.HistorySlot n (Nat.le_of_succ_le hk), p q.castSucc) ∧
      ∀ b, p (.last hk b) := by
  refine ⟨fun h ↦ ⟨fun q ↦ h _, fun b ↦ h _⟩, fun ⟨h, h'⟩ ⟨i, b⟩ ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => exact h' b
  | cast i => exact h ⟨i, b⟩

/-- The side of the cube of a slot divides that of the cubes of `𝗋_n`. -/
theorem HistorySlot.side_dvd (q : C.HistorySlot n hn) :
    (C.s ((q.1 : ℕ) + 1) q.succ_le).side ∣ (C.r n hn).side :=
  (C.s_side_dvd_r _).trans (C.r_side_dvd_r_of_le (Nat.succ_le_of_lt q.1.isLt) hn)

/-- **Two indices agree on a set `S`** (Core, `def:local-density`): they agree at the slots
`(i, □)` with `□ ⊆ S`. -/
def AgreeOn {A : Type*} (S : Finset (Site C.size)) (𝔥 𝔥' : C.HistorySlot n hn → A) : Prop :=
  Set.EqOn 𝔥 𝔥' {q | q.sites ⊆ S}

theorem AgreeOn.symm {A : Type*} {S : Finset (Site C.size)} {𝔥 𝔥' : C.HistorySlot n hn → A}
    (h : C.AgreeOn S 𝔥 𝔥') : C.AgreeOn S 𝔥' 𝔥 :=
  Set.EqOn.symm h

theorem AgreeOn.mono {A : Type*} {S S' : Finset (Site C.size)} {𝔥 𝔥' : C.HistorySlot n hn → A}
    (h : C.AgreeOn S 𝔥 𝔥') (hS : S' ⊆ S) : C.AgreeOn S' 𝔥 𝔥' :=
  Set.EqOn.mono (fun _ hq ↦ Set.mem_ofPred.2 ((Set.mem_ofPred.1 hq).trans hS)) h

/-- The cube of `𝗋_n` which contains the cube `□` of a slot `(i, □)`. -/
def HistorySlot.parent (q : C.HistorySlot n hn) : (C.r n hn).Idx :=
  CubeGrid.parent (C.s ((q.1 : ℕ) + 1) q.succ_le) (C.r n hn) q.2

/-- The cube of a slot lies in a union `K` of cubes of `𝗋_n` iff its parent is a cube of `K`. -/
theorem HistorySlot.sites_subset_iff {q : C.HistorySlot n hn} {K : Finset (C.r n hn).Idx} :
    q.sites ⊆ (C.r n hn).unionSites K ↔ q.parent ∈ K :=
  CubeGrid.sites_subset_unionSites_iff q.side_dvd

/-- The cube of a slot lies in a union of cubes of `𝗋_n` iff one of its sites does. -/
theorem HistorySlot.sites_subset_iff_of_mem {q : C.HistorySlot n hn} {x : Site C.size}
    (hx : x ∈ q.sites) {A : Finset (Site C.size)} (hA : (C.r n hn).IsUnion A) :
    q.sites ⊆ A ↔ x ∈ A := by
  refine ⟨fun h ↦ h hx, fun h ↦ ?_⟩
  rw [← hA.unionSites_inner, HistorySlot.sites, CubeGrid.sites_subset_unionSites_iff q.side_dvd,
    CubeGrid.mem_inner, ← CubeGrid.mem_sites.1 hx, CubeGrid.parent_cubeOf q.side_dvd]
  exact hA x h

theorem HistorySlot.sites_nonempty (q : C.HistorySlot n hn) : q.sites.Nonempty :=
  ⟨_, CubeGrid.centre_mem_sites _⟩

/-- Every site lies in the cube of a slot of the order `n ≥ 1`. -/
theorem exists_slot_of_site (hn : n ≤ C.k) (h1 : 1 ≤ n) (x : Site C.size) :
    ∃ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 = n ∧ x ∈ q.sites := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact ⟨.last hn ((C.s (k + 1) hn).cubeOf x), rfl, CubeGrid.mem_sites_cubeOf x⟩

/-- Two indices agree on a union of cubes of `𝗋_n` iff they agree at the slots whose cubes have
their parents among these cubes. -/
theorem agreeOn_unionSites_iff {K : Finset (C.r n hn).Idx} {A : Type*}
    {𝔥 𝔥' : C.HistorySlot n hn → A} :
    C.AgreeOn ((C.r n hn).unionSites K) 𝔥 𝔥' ↔ ∀ q, q.parent ∈ K → 𝔥 q = 𝔥' q :=
  forall_congr' fun _ ↦ imp_congr_left HistorySlot.sites_subset_iff

end CubeSystem

/-- Two labels which agree in a set agree in its subsets. -/
theorem Label.AgreeIn.mono {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n} {S S' : Finset (Site C.size)}
    (h : ℓ.AgreeIn ℓ' S) (hS : S' ⊆ S) : ℓ.AgreeIn ℓ' S' := by
  have key : ∀ {A B : Finset (Site C.size)}, A ∩ S = B ∩ S → A ∩ S' = B ∩ S' := fun {A B} h ↦ by
    rw [← inter_eq_right.2 hS, ← inter_assoc, h, inter_assoc]
  exact fun j ↦ ⟨key (h j).1, key (h j).2.1, key (h j).2.2⟩

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n}

section

variable {S : Finset (Site C.size)} (h : ℓ.AgreeIn ℓ' S) {x : Site C.size} (hx : x ∈ S) (j : ℕ)

include h hx

/-- The domains of labels which agree in `S` have the same sites in `S`. -/
theorem AgreeIn.mem_Ω_iff : x ∈ ℓ.Ω j ↔ x ∈ ℓ'.Ω j := by
  simpa [hx] using Finset.ext_iff.1 (h j).1 x

/-- The regions of small fields of labels which agree in `S` have the same sites in `S`. -/
theorem AgreeIn.mem_Λ_iff : x ∈ ℓ.Λ j ↔ x ∈ ℓ'.Λ j := by
  simpa [hx] using Finset.ext_iff.1 (h j).2.1 x

/-- The sets `S_j` of labels which agree in `S` have the same sites in `S`. -/
theorem AgreeIn.mem_S_iff : x ∈ ℓ.S j ↔ x ∈ ℓ'.S j := by
  simpa [hx] using Finset.ext_iff.1 (h j).2.2 x

end

/-- The regions of large fields of labels which agree in `S` agree in the subsets of `S`. -/
theorem AgreeIn.Z_inter_eq {S T : Finset (Site C.size)} (h : ℓ.AgreeIn ℓ' S) (hT : T ⊆ S) (j : ℕ) :
    ℓ.Z j ∩ T = ℓ'.Z j ∩ T := by
  ext x
  simp only [Z, mem_inter, mem_compl]
  exact and_congr_left fun hx ↦ not_congr (h.mem_Λ_iff (hT hx) j)

/-- **The cubes in the regions of large fields of labels which agree in `S`** are the same among the
cubes which lie in `S`. -/
theorem AgreeIn.mem_largeCubes_iff {S : Finset (Site C.size)} (h : ℓ.AgreeIn ℓ' S) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.pi j hj).Idx} (hc : (C.pi j hj).sites c ⊆ S) :
    c ∈ ℓ.largeCubes j hj ↔ c ∈ ℓ'.largeCubes j hj := by
  rw [mem_largeCubes, mem_largeCubes, ← inter_eq_right, ← inter_eq_right, h.Z_inter_eq hc]

end Label

/-! ### Indices of the terms of a density -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- **A density indexed by histories** (Core, `def:local-density`): marks `A` with a trivial mark,
and for every term `t` an index `𝔥_t ∈ A^{𝒬_n}`, different terms having different indices; the
label of a term is then a function of its index (`label_eq_of_index_eq`).  The Core's marks are a
finite set; finiteness is not needed to state the definitions. -/
structure HistoryIndexing (ϱ : Density C G n) (hn : n ≤ C.k) (A : Type) where
  /-- The trivial mark. -/
  trivialMark : A
  /-- The index `𝔥_t` of a term. -/
  index : ϱ.Index → C.HistorySlot n hn → A
  /-- Different terms have different indices. -/
  injective_index : Function.Injective index

namespace HistoryIndexing

variable {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type} (I : ϱ.HistoryIndexing hn A)

/-- **The label of a term is a function of its index** (Core, `def:local-density`). -/
theorem label_eq_of_index_eq {t t' : ϱ.Index} (he : I.index t = I.index t') :
    (ϱ.term t).label = (ϱ.term t').label := by
  rw [I.injective_index he]

end HistoryIndexing

end Density

/-! ### The number `Ẽ_t` -/

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) {n : ℕ}
  (ℓ : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-- **The number `Ẽ_t` of a term** (Core, `def:local-density`): the constant `E` with the regular
terms and the `𝐑`-terms written without their values at the trivial pair,
`Ẽ_t = E + ∑_{j ≤ n} ∑_z (𝐄^{(j)} + 𝐄^{(j)}_c)(Λ_j, 1, z) + ∑_{j ≤ n} ∑_X 𝐑^{(j)}(X, 1)`, with the
sums
of `eq:density`: `z ∈ T^{(j)} ∩ Λ_j^{∼-1}`, and `X ⊆ Λ_j^{∼-1}` not collected. -/
def tildeConst : ℂ :=
  T.const +
    ∑ j : Fin n,
      ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
        ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z +
          (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z) +
    ∑ j : Fin n, ∑ X ∈ T.rDomains ℓ j,
      T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1)

/-- At the order `0`, `Ẽ_t = E`. -/
@[simp]
theorem tildeConst_of_ord_zero (ℓ : Label C 0) : T.tildeConst D ℓ a hG = T.const := by
  simp [tildeConst]

end TermAction

/-! ### The conditions (G₀) and (L) -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k}
  {A : Type}

namespace HistoryIndexing

variable (I : ϱ.HistoryIndexing hn A)

open Classical in
/-- **The condition (G₀) of `def:local-density` with the width `w`**: if two indices are trivial
at the slots with cubes in `K^{∼w} \ K^{∼-w}`, for a union `K` of cubes of `𝗋_n`, then the index
equal to the first at the slots with cubes in `K` and to the second at the others is the index of
a term. -/
def Glues (w : ℕ) : Prop :=
  ∀ (t₁ t₂ : ϱ.Index) (K : Finset (C.r n hn).Idx),
    (∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.r n hn).unionSites (Cubes.enlargeIter w K \ Cubes.shrink w K) →
        I.index t₁ q = I.trivialMark ∧ I.index t₂ q = I.trivialMark) →
      ∃ t, I.index t = fun q ↦
        if q.sites ⊆ (C.r n hn).unionSites K then I.index t₁ q else I.index t₂ q

/-- **The clause of the condition (L) on the sets of the labels** (Core, `def:local-density`), with
the width `w`: if the indices of two terms agree on `K^{∼w}`, for a union `K` of cubes of `𝗋_n`,
then the sets of their labels agree in `K^{∼(w-1)}`.  It is the clause `AgreeNear.labelSets` of the
condition `SatisfiesL` (`SatisfiesL.labelsLocal`), stated for itself because it needs neither the
component forms nor the constants, and because `lem:step-gluing` uses this clause only. -/
def LabelsLocal (w : ℕ) : Prop :=
  ∀ (K : Finset (C.r n hn).Idx) (t t' : ϱ.Index),
    C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t') →
      (ϱ.term t).label.AgreeIn (ϱ.term t').label
        ((C.r n hn).unionSites (Cubes.enlargeIter (w - 1) K))

variable {I} in
/-- Labels agree on `K` if the indices of the terms agree on `K^{∼w}`. -/
theorem LabelsLocal.agreeIn_of_enlargeIter {w : ℕ} (hL : I.LabelsLocal w)
    {t t' : ϱ.Index} {K : Finset (C.r n hn).Idx}
    (h : ∀ q : C.HistorySlot n hn, q.parent ∈ Cubes.enlargeIter w K → I.index t q = I.index t' q) :
    (ϱ.term t).label.AgreeIn (ϱ.term t').label ((C.r n hn).unionSites K) :=
  (hL K t t' (CubeSystem.agreeOn_unionSites_iff.2 h)).mono
    (CubeGrid.unionSites_mono (Cubes.subset_enlargeIter _ _))

variable {I} in
/-- **The label of a glued term**: the label of a term whose index is that of `t'` in `K` and
trivial, as that of `t'`, on the `w` layers outside agrees with the label of `t'` in `K`. -/
theorem LabelsLocal.agreeIn {w : ℕ} (hL : I.LabelsLocal w) {t t' : ϱ.Index}
    {K : Finset (C.r n hn).Idx}
    (hin : ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.r n hn).unionSites K → I.index t q = I.index t' q)
    (hout : ∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.r n hn).unionSites (Cubes.enlargeIter w K \ K) →
        I.index t q = I.trivialMark ∧ I.index t' q = I.trivialMark) :
    (ϱ.term t).label.AgreeIn (ϱ.term t').label ((C.r n hn).unionSites K) :=
  hL.agreeIn_of_enlargeIter fun q hq ↦ by
    by_cases h : q.parent ∈ K
    · exact hin q (CubeSystem.HistorySlot.sites_subset_iff.2 h)
    · obtain ⟨h₁, h₂⟩ := hout q (CubeSystem.HistorySlot.sites_subset_iff.2 (mem_sdiff.2 ⟨hq, h⟩))
      rw [h₁, h₂]

variable [CompactSpace G.carrier] [NeZero N]

open Classical in
/-- **The agreement of two terms near a union `K` of cubes of `𝗋_n`** (Core, `def:local-density`(L),
the conclusion, for terms whose indices agree on `K^{∼w}`), with the component forms `f` of the
terms and the local numbers `e`:

* the sets of the two labels agree in `K^{∼(w-1)}`;
* the components of `Z_n` in `K` of the first term are components of the second, with the same
  measures on the same fields;
* the `𝐑`-terms of the first term with support in `K` are terms of the second, with the same
  function;
* the boundary terms and the relic terms of the first term with support in `K` are terms of the
  second, **with the same supports** (partial, ledger #112: the functions are not compared);
* `Ẽ_t − Ẽ_{t'}` is the sum over the slots `(i, □)` with `□ ⊄ K` of
  `e(i, □; 𝔥_t) − e(i, □; 𝔥_{t'})`. -/
structure AgreeNear (c : DensityConstants C G) (f : ∀ t, (ϱ.term t).ComponentForm) (w : ℕ)
    (e : C.HistorySlot n hn → (C.HistorySlot n hn → A) → ℂ) (K : Finset (C.r n hn).Idx)
    (t t' : ϱ.Index) : Prop where
  /-- The sets of the two labels agree in `K^{∼(w-1)}`. -/
  labelSets : (ϱ.term t).label.AgreeIn (ϱ.term t').label
    ((C.r n hn).unionSites (Cubes.enlargeIter (w - 1) K))
  /-- The components of `Z_n` in `K` are the same, with the same measures on the same fields. -/
  components : ∀ X ∈ (ϱ.term t).label.largeComponents,
    (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K → Nonempty ((f t).SameOn (f t') X)
  /-- The `𝐑`-terms with support in `K` are terms of the other, with the same function. -/
  rTerm : ∀ (j : Fin n), ∀ X ∈ (ϱ.term t).action.rDomains (ϱ.term t).label j,
    ((ϱ.term t).rFamily j).sites X ⊆ (C.r n hn).unionSites K →
      X ∈ (ϱ.term t').action.rDomains (ϱ.term t').label j ∧
        ((ϱ.term t).rFamily j).SameTermAt ((ϱ.term t').rFamily j) X
  /-- The boundary terms with support in `K` are terms of the other term, with the same support. -/
  boundary : ∀ (j : Fin n), ∀ X ∈ (ϱ.term t).label.boundaryDomains j,
    ((ϱ.term t).bFamily j).support X ⊆ (C.r n hn).unionSites K →
      X ∈ (ϱ.term t').label.boundaryDomains j ∧
        ((ϱ.term t').bFamily j).support X = ((ϱ.term t).bFamily j).support X
  /-- The relic terms with support in `K` are relic terms of the other term, with the same marked
  cube and support. -/
  relic : ∀ r (hr : r ∈ (ϱ.term t).label.relics),
    ((ϱ.term t).relicTerm r hr).term.support {((ϱ.term t).relicTerm r hr).cube} ⊆
        (C.r n hn).unionSites K →
      ∃ hr' : r ∈ (ϱ.term t').label.relics,
        ((ϱ.term t').relicTerm r hr').cube = ((ϱ.term t).relicTerm r hr).cube ∧
          ((ϱ.term t').relicTerm r hr').term.support {((ϱ.term t').relicTerm r hr').cube} =
            ((ϱ.term t).relicTerm r hr).term.support {((ϱ.term t).relicTerm r hr).cube}
  /-- `Ẽ_t − Ẽ_{t'}` is a sum of the local numbers `e` over the slots outside `K`. -/
  tildeConst : (ϱ.term t).action.tildeConst ϱ.couplings (ϱ.term t).label (C.spacing 0) c.hG -
      (ϱ.term t').action.tildeConst ϱ.couplings (ϱ.term t').label (C.spacing 0) c.hG =
    ∑ q ∈ univ.filter fun q : C.HistorySlot n hn ↦ ¬ q.sites ⊆ (C.r n hn).unionSites K,
      (e q (I.index t) - e q (I.index t'))

/-- A term agrees with itself near every union of cubes. -/
theorem agreeNear_self (c : DensityConstants C G) (f : ∀ t, (ϱ.term t).ComponentForm) (w : ℕ)
    (e : C.HistorySlot n hn → (C.HistorySlot n hn → A) → ℂ) (K : Finset (C.r n hn).Idx)
    (t : ϱ.Index) : I.AgreeNear c f w e K t t where
  labelSets := Label.AgreeIn.refl _ _
  components _ hX _ := ⟨DensityTerm.ComponentForm.SameOn.refl (f t) hX⟩
  rTerm _ _ hX _ := ⟨hX, RTermFamily.SameTermAt.refl _ _⟩
  boundary _ _ hX _ := ⟨hX, rfl⟩
  relic _ hr _ := ⟨hr, rfl, rfl⟩
  tildeConst := by simp

/-- **The condition (L) of `def:local-density` with the width `w`** (the Core's `c`), for the
component forms `f` of the terms: there are numbers `e(i, □; 𝔥)` which depend on the index `𝔥`
only through its values at the slots with cubes in `□^{∼w}`, such that any two terms whose
indices agree on `K^{∼w}`, for a union `K` of cubes of `𝗋_n`, agree near `K` (`AgreeNear`).

**Partial** (ledger #112): the boundary and relic terms with support in `K` are compared by their
supports only, not by their functions, and the clause on the collected boundary terms is missing
(ledger #113; see the module docstring).  Gate: until it is complete, a theorem takes `SatisfiesL`
as a hypothesis only to read off it a clause which is stated in full, or what a partial clause does
state, the supports. -/
def SatisfiesL (c : DensityConstants C G) (f : ∀ t, (ϱ.term t).ComponentForm) (w : ℕ) : Prop :=
  ∃ e : C.HistorySlot n hn → (C.HistorySlot n hn → A) → ℂ,
    (∀ q 𝔥 𝔥', C.AgreeOn (q.nbhd w) 𝔥 𝔥' → e q 𝔥 = e q 𝔥') ∧
      ∀ (K : Finset (C.r n hn).Idx) (t t' : ϱ.Index),
        C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t') →
          I.AgreeNear c f w e K t t'

variable {I} in
/-- **The condition (L) gives its clause on the sets of the labels.** -/
theorem SatisfiesL.labelsLocal {c : DensityConstants C G} {f : ∀ t, (ϱ.term t).ComponentForm}
    {w : ℕ} (h : I.SatisfiesL c f w) : I.LabelsLocal w := by
  obtain ⟨_, -, h⟩ := h
  exact fun K t t' hK ↦ (h K t t' hK).labelSets

section Clauses

variable {I} {c : DensityConstants C G} {f : ∀ t, (ϱ.term t).ComponentForm} {w : ℕ}
  {K : Finset (C.r n hn).Idx} {t t' : ϱ.Index}

/-- **The condition (L) for the measures of the components**: the components of `Z_n` in `K` of a
term are components, with the same measures on the same fields, of every term whose index agrees
with that of the first on `K^{∼w}`. -/
theorem SatisfiesL.nonempty_sameOn (h : I.SatisfiesL c f w)
    (hK : C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t'))
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ (ϱ.term t).label.largeComponents)
    (hXK : (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K) :
    Nonempty ((f t).SameOn (f t') X) :=
  let ⟨_, _, h⟩ := h
  (h K t t' hK).components X hX hXK

/-- **The condition (L) for the `𝐑`-terms**: the `𝐑`-terms with support in `K` of a term are terms,
with the same function, of every term whose index agrees with that of the first on `K^{∼w}`. -/
theorem SatisfiesL.mem_rDomains_and_sameTermAt (h : I.SatisfiesL c f w)
    (hK : C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t'))
    {j : Fin n} {X : Finset (C.pi ((j : ℕ) + 1) ((ϱ.term t).label.succ_le_k j)).Idx}
    (hX : X ∈ (ϱ.term t).action.rDomains (ϱ.term t).label j)
    (hXK : ((ϱ.term t).rFamily j).sites X ⊆ (C.r n hn).unionSites K) :
    X ∈ (ϱ.term t').action.rDomains (ϱ.term t').label j ∧
      ((ϱ.term t).rFamily j).SameTermAt ((ϱ.term t').rFamily j) X :=
  let ⟨_, _, h⟩ := h
  (h K t t' hK).rTerm j X hX hXK

/-- **The condition (L) for the supports of the boundary terms**: the boundary terms with support in
`K` of a term are boundary terms, with the same support, of every term whose index agrees with that
of the first on `K^{∼w}`.  The functions are not compared (ledger #112). -/
theorem SatisfiesL.mem_boundaryDomains_and_support_eq (h : I.SatisfiesL c f w)
    (hK : C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t'))
    {j : Fin n} {X : Finset (C.pi ((j : ℕ) + 1) ((ϱ.term t).label.succ_le_k j)).Idx}
    (hX : X ∈ (ϱ.term t).label.boundaryDomains j)
    (hXK : ((ϱ.term t).bFamily j).support X ⊆ (C.r n hn).unionSites K) :
    X ∈ (ϱ.term t').label.boundaryDomains j ∧
      ((ϱ.term t').bFamily j).support X = ((ϱ.term t).bFamily j).support X :=
  let ⟨_, _, h⟩ := h
  (h K t t' hK).boundary j X hX hXK

/-- **The condition (L) for the supports of the relic terms**: the relic terms with support in `K`
of a term are relic terms, with the same marked cube and support, of every term whose index agrees
with that of the first on `K^{∼w}`.  The functions are not compared (ledger #112). -/
theorem SatisfiesL.exists_relicTerm_support_eq (h : I.SatisfiesL c f w)
    (hK : C.AgreeOn ((C.r n hn).unionSites (Cubes.enlargeIter w K)) (I.index t) (I.index t'))
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ (ϱ.term t).label.relics)
    (hrK : ((ϱ.term t).relicTerm r hr).term.support {((ϱ.term t).relicTerm r hr).cube} ⊆
      (C.r n hn).unionSites K) :
    ∃ hr' : r ∈ (ϱ.term t').label.relics,
      ((ϱ.term t').relicTerm r hr').cube = ((ϱ.term t).relicTerm r hr).cube ∧
        ((ϱ.term t').relicTerm r hr').term.support {((ϱ.term t').relicTerm r hr').cube} =
          ((ϱ.term t).relicTerm r hr).term.support {((ϱ.term t).relicTerm r hr).cube} :=
  let ⟨_, _, h⟩ := h
  (h K t t' hK).relic r hr hrK

end Clauses

/-- **The density is local with the width `w`** (Core, `def:local-density`): `w ≥ 1`, and the
conditions (L) (`SatisfiesL`, partial: boundary and relic terms compared by their supports only,
ledger #112) and (G₀) (`Glues`) hold. -/
def IsLocal (c : DensityConstants C G) (f : ∀ t, (ϱ.term t).ComponentForm) (w : ℕ) : Prop :=
  1 ≤ w ∧ I.SatisfiesL c f w ∧ I.Glues w

end HistoryIndexing

end Density

/-! ### The count of the boundary terms -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **`i(X)`** (Core, the remark after `def:density`): the largest `i ≤ n` for which a site of the
set `S` (the support `X^♮` of a boundary or relic term) lies in `Ω_i`, and `0` if there is none. -/
def topLayer (S : Finset (Site C.size)) : ℕ :=
  ((range (n + 1)).filter fun i ↦ ¬ Disjoint S (ℓ.Ω i)).sup id

/-- **`ī(X) = max {i(X), j}`** for a term of the scale `j` with the support `S`. -/
def layerIndex (S : Finset (Site C.size)) (j : ℕ) : ℕ := max (ℓ.topLayer S) j

theorem topLayer_le (S : Finset (Site C.size)) : ℓ.topLayer S ≤ n :=
  Finset.sup_le fun _ hi ↦ Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1)

theorem le_topLayer {S : Finset (Site C.size)} {i : ℕ} (hi : i ≤ n) (h : ¬ Disjoint S (ℓ.Ω i)) :
    i ≤ ℓ.topLayer S :=
  Finset.le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hi), h⟩)

end Label

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- **A domain counted in `eq:countable` for its boundary term** (Core, the remark after
`def:density`), at the scale `i` and the cube `Δ` of `π_i`: `X ∈ 𝐃_{j+1}` is a domain of a
boundary term of the scale `j + 1 ≤ i` which does not vanish identically, `ī(X) = i`, and
`Δ ⊆ X^{(i)}`, the union of the cubes of `π_i` which meet the interior of `X`. -/
def CountsBoundary (i : ℕ) (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx) (j : Fin n)
    (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx) : Prop :=
  X ∈ t.label.boundaryDomains j ∧ ¬ (t.bFamily j).VanishesAt X ∧
    t.label.layerIndex ((t.bFamily j).support X) (j + 1) = i ∧
    Δ ∈ CubeGrid.cover (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)) (C.pi i hi) X

/-- **A domain counted in `eq:countable` for a relic term** (Core, the remark after
`def:density`): `X` is the domain `{□}` of the marked cube of a relic term of the scale `j + 1`
which does not vanish identically, `ī(X) = i`, and `Δ ⊆ X^{(i)}`. -/
def CountsRelic (i : ℕ) (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx) (j : Fin n)
    (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx) : Prop :=
  ∃ r, ∃ hr : r ∈ t.label.relics, r.1 = (j : ℕ) + 1 ∧
    (C.pi r.1 (t.label.relic_scale_le_k hr)).sites (t.relicTerm r hr).cube =
      (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).unionSites X ∧
    ¬ (t.relicTerm r hr).term.VanishesAt {(t.relicTerm r hr).cube} ∧
    t.label.layerIndex ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}) r.1 = i ∧
    Δ ∈ CubeGrid.cover (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)) (C.pi i hi) X

open Classical in
/-- **The sum of `eq:countable`** for the term, at the scale `i` and the cube `Δ` of `π_i` (Core,
the remark after `def:density`): the sum of `e^{-(κ_c + 1) d_j(X)}` over the pairs `(j, X)` of a
scale `j ≤ i` and a domain `X ∈ 𝐃_j` whose boundary term (`CountsBoundary`) or relic term
(`CountsRelic`) does not vanish identically, with `ī(X) = i` and `Δ ⊆ X^{(i)}`. -/
def boundaryCount (i : ℕ) (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx) : ℝ :=
  ∑ j : Fin n, ∑ X ∈ (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter
      (fun X ↦ (j : ℕ) + 1 ≤ i ∧ (t.CountsBoundary i hi Δ j X ∨ t.CountsRelic i hi Δ j X)),
    Real.exp (-(kappaC + 1) * (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize X)

/-- **The boundary terms of the term are countable** (Core, `eq:countable`): for every `i ≤ n` and
every cube `Δ` of `π_i`, the sum `boundaryCount` is at most `2 c_dom`, `c_dom` being
`PolymerGrid.D7`. -/
def HasCountableBoundaryTerms : Prop :=
  ∀ i (hi : i ≤ n) (Δ : (C.pi i (hi.trans t.label.ord_le)).Idx),
    t.boundaryCount i (hi.trans t.label.ord_le) Δ ≤ 2 * PolymerGrid.D7

/-- A term of the order `0` has no boundary or relic terms. -/
theorem boundaryCount_of_ord_zero (t : CoreTerm C G 0) (i : ℕ) (hi : i ≤ C.k)
    (Δ : (C.pi i hi).Idx) : t.boundaryCount i hi Δ = 0 := by
  rw [boundaryCount, Finset.univ_eq_empty, Finset.sum_empty]

/-- The boundary terms of a term of the order `0` are countable. -/
theorem hasCountableBoundaryTerms_of_ord_zero (t : CoreTerm C G 0) :
    t.HasCountableBoundaryTerms := fun i _ Δ ↦
  (boundaryCount_of_ord_zero t i _ Δ).le.trans (mul_pos two_pos PolymerGrid.D7_pos).le

end CoreTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier]

/-- **The boundary terms of a density are countable** (Core, the remark after `def:density`,
`eq:countable`; a hypothesis of `thm:step-density`): those of every term. -/
def HasCountableBoundaryTerms (ϱ : Density C G n) : Prop :=
  ∀ t, (ϱ.term t).HasCountableBoundaryTerms

omit [CompactSpace G.carrier] in
/-- The boundary terms of `ϱ` with other shared data are countable iff those of `ϱ` are: the count
reads the terms only. -/
@[simp]
theorem hasCountableBoundaryTerms_withCouplings (ϱ : Density C G n) (D : DensityCouplings N C) :
    (ϱ.withCouplings D).HasCountableBoundaryTerms ↔ ϱ.HasCountableBoundaryTerms :=
  Iff.rfl

/-- The boundary terms of the density `ϱ₀` are countable. -/
theorem hasCountableBoundaryTerms_initial (g : ℕ → ℝ) :
    (initial (C := C) (G := G) g).HasCountableBoundaryTerms :=
  fun _ ↦ CoreTerm.hasCountableBoundaryTerms_of_ord_zero _

/-- **The indexing of `ϱ₀` by the empty history**: `𝒬_0` is empty, and `ϱ₀` has one term. -/
def initialIndexing (g : ℕ → ℝ) (A : Type) (a : A) :
    (initial (C := C) (G := G) g).HistoryIndexing (Nat.zero_le _) A where
  trivialMark := a
  index _ := fun q ↦ q.1.elim0
  injective_index _ _ _ := rfl

/-- The indexing of `ϱ₀` satisfies (G₀) with every width. -/
theorem glues_initialIndexing (g : ℕ → ℝ) (A : Type) (a : A) (w : ℕ) :
    (initialIndexing (C := C) (G := G) g A a).Glues w :=
  fun t₁ _ _ _ ↦ ⟨t₁, funext fun q ↦ q.1.elim0⟩

end Density

end WilsonLoop

end CoreLean
